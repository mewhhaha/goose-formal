"""Check the statement cursor in opt_for_unconditional_push_sym (#186).

Run python3 tests/push_cursor.py path/to/module.json on an -O2 selfhost
archive. Step proofs and runtime controls here issue no receipt.
The inner array and the recursive cleanliness check remain outside the
source claim. The actual engine runs the entire unmodified caller too.
"""
import gc
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from guarded_flat import probe
from recursive_wasm import reject
from tools import manifest
from trusted import capture, kernel, layout, reference, syntax, wasm
from trusted.modulecheck import declarations, same

NAME = "opt_for_unconditional_push_sym"
CLEAN = "opt_for_body_clean_for_push"


class Lookup(capture.Projection):
    """Stop only at the fixed-size temporary on a successful local array test."""

    def loop_statements(self, fn, items, scope, place):
        if (not items or items[0]["kind"] != 10 or self.tokens[items[0]["token"]]["text"] != "inner"
                or self.tokens[fn["token"]]["text"] != NAME):
            return super().loop_statements(fn, items, scope, place)
        inner, budget, check = items
        array = capture.row(self.types, inner["type_id"])
        same([array[k] for k in ("kind", "element", "count", "size")], [5, 5, 16, 128], "i64[16]")
        fill = self.node(inner["right"])
        same((fill["kind"], fill["type_id"]), (25, inner["type_id"]), "repeated array")
        same(self.tokens[budget["token"]]["text"], "budget", "budget binding")
        for node, value in ((fill["first"], 0), (fill["right"], 16), (budget["right"], 512)):
            literal = self.node(node)
            same((literal["kind"], literal["integer"]), (12, value), "cleanliness check argument")
        call = self.node(check["left"])
        same((check["kind"], call["kind"], self.tokens[call["token"]]["text"]), (27, 20, CLEAN), "cut")
        for n in self.below(inner):
            if n["type_id"] >= 0:
                capture.row(self.types, n["type_id"])
        # Preserve the shape of the decoded loop nest. The generated fill
        # makes 16 stores and a final test. No execution proof uses this fuel.
        place.loops.append({"limit": ["literal", array["count"] + 1], "loops": []})
        return self.stop(CLEAN, items)


def lookup(ir, root):
    # Scoped to this test. Never add a successful predicate to the
    # verifier's error reporters or accept its result as an assumption.
    with patch.object(capture, "Projection", Lookup):
        projected = capture.capture_root(ir, root, general=True)
    evidence = projected.evidence
    same(evidence["stops"], [CLEAN], "source boundary")
    same([f["function"] for f in evidence["functions"]], [NAME, "opt_unwrap_deref", "opt_local_array_sym"],
         "projected helper calls")
    return projected


def inputs(path):
    folder, report, _ = manifest.load_archive(path, None, None)
    same(report["optimization"], 2, "compiler optimization")

    def read(file, sha):
        data = (folder / file).read_bytes()
        same(kernel.digest(data), sha, str(file))
        return data

    ir = json.loads(read("Checked.json", report["ir_sha256"]).decode())
    module = read("Module.wasm", report["wasm_sha256"])
    binary = layout.layout(module)
    indices = layout.checked_indices(ir, binary, json.loads(read("Stats.json", report["stats_sha256"])))
    decls = declarations(ir, Path(ir["sources"][0]).parent)
    root, = (i for i, (name, _, _) in decls.items() if name == NAME)
    clean, = (i for i, (name, _, _) in decls.items() if name == CLEAN)
    projected = lookup(ir, root)
    sources = {}
    for i in syntax.indices(projected.checked_rows):
        file = ir["sources"][i]
        sources[i] = read(file, report["sources_sha256"][file])
    source = Path(ir["sources"][decls[root][2]])
    target = wasm.decode(ir, projected, source, indices, binary)
    same(target.metadata["scratch_bytes"], 264, "caller scratch")
    same(target.metadata["function_index"], indices[root], "caller index")
    same([entry["name"] for entry in target.metadata["callees"]], ["$resolve"], "linked resolver")
    # No semantics for the recursive call. In the quoted machine it is a
    # fault, so a successful step cannot have passed through it.
    resolver, = (entry["function_index"] for entry in target.metadata["callees"])
    start, end = target.metadata["instruction_offset"], target.metadata["end_offset"]
    body = wasm.Body.read(layout.Reader(module[start:end]), {resolver: 2}.get, [])
    same(body.code.count(f"W.DeadCall{{{wasm.groups(indices[clean])}}}"), 1, "unproved recursive helper")
    syntax.check_syntax(projected.evidence, projected.checked_rows, sources, target.metadata)
    layout.audit_layout(module, target.metadata, projected.evidence["functions"])
    return projected, target, module


def changes(module, target):
    # Relative to the instruction span. Preserve all instruction lengths
    # and Wasm types. The last header uses 15 as a temporary. Move it to
    # 16 before selecting 15 for the index, or the mutant would use a
    # pointer instead of the expression and would only exercise a trap.
    rename = [(3079, 15, 16), (3087, 15, 16), (3093, 15, 16)]
    edits = {
        "rename": rename,
        "wrong": [*rename, (3104, 14, 15)],
        "stale": [(551, 15, 16)],       # leave call at st
        "test": [(617, 15, 14)],        # read kind at st
        "other": [(1236, 24, 25)],      # test a different builtin
    }
    start, end = target["instruction_offset"], target["end_offset"]
    for label, patch_set in edits.items():
        data = bytearray(module)
        for offset, old, new in patch_set:
            same(data[start + offset], old, label)
            data[start + offset] = new
        changed = bytes(data)
        layout.layout(changed).body(target["function_index"])
        yield label, [(start + pos, a, b) for pos, a, b in patch_set], changed[start:end]


def variants(module, target, work):
    data = {"sha": kernel.digest(module), "index": target["function_index"], "edits": {}}
    resolver, = (entry["function_index"] for entry in target["callees"])
    ops = ["import Base", "import ./Wasm.bend as W", "import ./Encode.bend as E",
           "import ./Target.bend as T", "import ./PushStep.bend as P", "import ./PushGuard.bend as H", ""]
    start, end = target["instruction_offset"], target["end_offset"]
    original = module[start:end]
    bodies = {}
    for label, patch_set, code in changes(module, target):
        data["edits"][label] = patch_set
        bodies[label] = code

    # Each original quote is proved equal to its slice of the linked
    # caller. Re-encode each altered slice before testing its execution.
    for base, edits, begin, stop, linked in (
        ("copy", ("stale",), 332, 553, "P.select()"),
        ("guard", ("test", "other"), 555, 1361, "H.tests()"),
        ("original", ("rename", "wrong"), 3049, None, "P.advance()"),
    ):
        for label in (base, *edits):
            code = original if label == base else bodies[label]
            if stop is None:
                # Include the branch back to the loop and the exact loop delimiter.
                cursor = layout.Reader(code[begin:])
                tree = wasm.sequence(cursor, {resolver: 2}.get)
                raw = cursor.data[:cursor.i]
                full = wasm.Body.read(layout.Reader(code), {resolver: 2}.get, [])
                same(full.code.count(tree), 1, "unique backedge")
                encode = f"E.bytes({label}())"
            else:
                # These prefixes have an open continuation. Terminate it for
                # decoding and omit that delimiter from the byte comparison.
                raw = code[begin:stop]
                tree = wasm.Body.read(layout.Reader(raw + b"\x0b"), {resolver: 2}.get, []).code
                encode = f"E.emit({label}(),[])"
            tree = tree.replace(f"callee{resolver}()", f"T.callee{resolver}()")
            ops.extend([f"def {label}() -> W.Code:", f"  {tree}", "",
                        f"def {label}_bytes() -> {{{encode} == {wasm.byte_list(raw)} : List<&2,Nat>}}:",
                        "  {==}", ""])
        ops.extend([f"def {base}_link() -> {{{base}() == {linked} : W.Code}}:", "  {==}", ""])
    (work / "PushEdits.bend").write_text("\n".join(ops))
    return data


def audit(projected, target, module, work, book):
    source = projected.evidence
    functions = source["functions"]
    signature = {**functions[0], "parameters": projected.parameters, "memory": projected.memory}
    kernel.audit_tree(book, (work / "Capture.bend").read_text(), functions)
    kernel.audit_inputs(book, signature, source, NAME, target)
    functions = {}
    kernel.audit_encoding(book, module, target, functions=functions)
    kernel.audit_links(book, module, target, functions=functions)
    kernel.audit_profile(module, target, functions, signature)
    kernel.audit_scratch(book, target["scratch_bytes"])
    for _, _, code in changes(module, target):
        changed = module[:target["instruction_offset"]] + code + module[target["end_offset"]:]
        reject("Wasm instructions differ", kernel.audit_encoding, book, changed, target)
    print("Checked the captured source and linked caller, rejected all changed body bytes", flush=True)


def source_changes(work, defs):
    # Recheck the existing theorem with a changed term, independently of
    # the byte comparisons. Both source arms share the same continuation.
    source = (work / "Capture.bend").read_text()
    tree = source.split("def tree() -> G.Expr:\n  ")[1].split("\n\ndef inputs(")[0]
    name, replacement = "Capture_3a_tree", "Capture_3a_changed"
    left = "G.Column{G.Member{0n, 4n}, G.Pair{G.Widen32{G.Name{5n}}, G.Integer{7n}}}"
    kind = "G.Name{5n}}, G.Integer{2n}}}}, G.Constant{2n, 20n}"
    link = "G.Widen32{G.Name{4n}}, G.Integer{6n}"
    shape = "PushSource_3a_shape"
    for goal in ("captured", "no__name", shape):
        probe(work, defs, "original", {}, goal, check_encoding=False)
    for label, old, new, n, goal in (
        ("stale call", left, "G.Name{4n}", 1, "captured"),
        ("test the statement", kind, kind.replace("{5n}", "{4n}"), 2, shape),
        ("expression next", link, link.replace("{4n}", "{5n}"), 4, "captured"),
        ("expression next after receiver", link, link.replace("{4n}", "{5n}"), 4, "no__name"),
    ):
        same(tree.count(old), n, label)
        term = kernel.capture_term(tree.replace(old, new), len(defs[name]))
        defs[replacement] = f"{replacement} : Goose_3a_Expr =\n  {term}"
        probe(work, defs, label, {name: replacement}, goal, check_encoding=False)


def check(path):
    projected, target, module = inputs(path)
    gc.collect()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for folder in (ROOT / "src", Path(__file__).with_suffix("")):
            for file in folder.glob("*.bend"):
                shutil.copy(file, work)
        (work / "Capture.bend").write_text(projected.modules()["Capture.bend"])
        quote, _ = target.modules(projected, manual=True)
        quote, marker, _ = quote.partition("law execution:")
        same(marker, "law execution:", "boundary of whole-caller theorem")
        # Keep the byte, call graph, scratch and limits proofs. The final
        # execution and refinement theorems require a whole-caller model.
        unused = ("import ./Model.bend ", "import ./Memory.bend ", "import ./Refine.bend ")
        (work / "Target.bend").write_text("".join(line for line in quote.splitlines(True)
                                                if not line.startswith(unused)))
        plans = variants(module, target.metadata, work)
        subprocess.run(["node", Path(__file__).with_suffix(".mjs"), path.parent / "Module.wasm"],
                       input=json.dumps(plans), text=True, check=True)
        subprocess.run([sys.executable, ROOT / "trusted/bend.py", "bend", "PushCases.bend", "-o", "Proof.bendtt"],
                       cwd=work, check=True)
        kernel.kernel_check(work)
        book = (work / "Proof.bendtt").read_text()
        reference.audit(work, book, target=True, contracts=False)
        audit(projected, target.metadata, module, work, book)
        defs = reference.declarations(book)
        # Demand the symbolic comparisons too, even if a future elaborator
        # discards imports that the concrete witness does not call.
        expected = {"PushStart_3a_first", "PushStart_3a_captured", "PushStart_3a_source", "PushStart_3a_linked",
                    "PushStart_3a_prepared", "PushSource_3a_actual", "PushAgreement_3a_copied",
                    "PushAgreement_3a_agrees", "PushAgreement_3a_advanced", "PushAgreement_3a_prefix",
                    "PushGuard_3a_copied",
                    "PushGuard_3a_joined", "PushGuard_3a_cursor", "PushGuard_3a_program", "PushGuard_3a_erased",
                    "complete", "no__name", "independent", "expression", "renamed", "mistaken"}
        expected.update(f"PushEdits_3a_{name}__link" for name in ("copy", "guard", "original"))
        expected.update(f"PushEdits_3a_{name}__bytes" for name in ("copy", "guard", "original", *plans["edits"]))
        same(expected - defs.keys(), set(), "missing step proofs")
        source_changes(work, defs)
        for goal, original, changes in (
            ("PushStep_3a_copy", "PushStep_3a_select", ("stale",)),
            ("PushGuard_3a_guard", "PushGuard_3a_tests", ("test", "other")),
            ("PushStep_3a_next", "PushStep_3a_advance", ("wrong",)),
            ("advance", "PushStep_3a_advance", ("wrong",)),
        ):
            probe(work, defs, "original", {}, goal, check_encoding=False)
            for change in changes:
                probe(work, defs, change, {original: "PushEdits_3a_" + change}, goal, check_encoding=False)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
