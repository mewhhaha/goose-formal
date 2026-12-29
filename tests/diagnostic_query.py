"""Check both source readings of the query and the optimized empty-input paths."""
import json
from pathlib import Path
import shutil
import subprocess
import sys

import diagnostic_sweep
import diagnostic_translation
from prefix_frames import HERE, ROOT
from decimal_initializer import reject
from tools import extractor
from trusted import bend, capture, kernel, reference, syntax, wasm
from trusted.contracts import parse_contracts

NAME = "diag_edit_distance"
PROOFS = HERE / "diagnostic_query_proofs"
CONDITIONS = ROOT / "examples/checker/edit-distance/conditions.json"


def projected(selector, ir, idx, indices, binary, files, data, folder, archive):
    cap = selector.capture(NAME, None, idx, general=True)
    target = wasm.decode(ir, cap, Path(ir["sources"][idx]), indices, binary)
    meta = target.metadata
    syntax.check_syntax(cap.evidence, cap.checked_rows, {i: files[i] for i in syntax.indices(cap.checked_rows)}, meta)
    kernel.audit_layout(data, meta, cap.evidence["functions"])
    assert meta["function_index"] == 595 and meta["scratch_bytes"] == 3120
    assert meta["frame_limits"] == 1
    assert [(f["function"], f["root"]) for f in cap.evidence["functions"]] == [(NAME, 89472), ("diag_lower_byte", 89451)]
    fixed = {"limit": ["sum", ["literal", 65], ["literal", 1]], "loops": []}
    inner = {"limit": ["length", 1], "loops": []}
    outer = {"limit": ["length", 0], "loops": [inner, fixed]}
    # The repeat expressions account for the first three compiled loops.
    assert cap.evidence["functions"][0]["loops"] == [fixed, fixed, fixed, fixed, outer]
    return cap, meta, target.modules(cap)[0], folder / "Checked.json", archive["ir_sha256"]


def quote(work, declarations):
    # Keep the actual linked quote and its structural checks. Instantiate
    # only the two empty paths of the generated execution proposition.
    prefix, sep, laws = declarations.partition("law execution:")
    assert sep and "law linkage:" in prefix and "law scratch:" in prefix
    for extra in ("Model.bend as Model", "Refine.bend as R", "Memory.bend as Memory"):
        prefix = prefix.replace(f"import ./{extra}\n", "")
    (work / "Target.bend").write_text(prefix)
    [goal] = [line.strip() for line in laws.partition("law compiled:")[0].splitlines() if line.startswith("  {W.looped(")]
    assert goal.endswith(" == G.eval(C.tree(), C.inputs(p0, p1, p2), S.Modulo{m}) : S.Value}")
    goal = goal.replace("code()", "T.code()").replace(" inputs(", " T.inputs(")
    text = """import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Capture.bend as C
import ./Model.bend as M
import ./Target.bend as T
import ./Entry.bend as E
import ./DistanceLimit.bend as Limit

"""
    for name, a, b, binders in [("left", "Nil{}", "ys", "+ys: List<&2,Nat>"),
                                ("right", "Con{x,xs}", "Nil{}", "+x: Nat,+xs: List<&2,Nat>")]:
        result = goal.replace("p0", a).replace("p1", b)
        text += f"""def {name}({binders},+p2: Nat,ptr0: Nat,ptr1: Nat,+m: Nat) ->
  {result}:
  {{==}}

def {name}_exact({binders},+p2: Nat) ->
  {{M.run({a},{b},p2) == G.eval(C.tree(), C.inputs({a},{b},p2), S.Exact{{}}) : S.Value}}:
  {{==}}

"""
    (work / "Verify.bend").write_text(text)


def reject_changes(book, source, functions, raw, evidence):
    # Keep the checked book fixed. Change the final column, the actual
    # inlined helper's source and the increment in the contract in turn.
    for label, term, before, after in (
        ("tree", "G.Column{G.Name{7n}, G.Pair{G.Name{4n}, G.Integer{0n}}}", "4n", "3n"),
        ("body1", "G.Binary{S.Ge{}, G.Name{14n}, G.Integer{65n}}", "65n", "66n"),
    ):
        assert source.count(term) == 1
        changed = source.replace(term, term.replace(before, after))
        reject(f"captured {label} differs from BendTT", kernel.audit_tree, book, changed, functions)
    sentinel = b'["add-safe", "limit", 1]'
    assert raw.count(sentinel) == 1
    changed = parse_contracts(raw.replace(sentinel, sentinel.replace(b"1", b"2")), evidence)
    reject("contract: unexpected entry definition in BendTT", changed.audit, book, kernel.contract_nat, kernel.constructor)


def prepare(work, companion):
    cap, _, _, source, digest = companion
    for folder in (ROOT / "src", PROOFS):
        for path in folder.glob("*.bend"):
            shutil.copyfile(path, work / path.name)
    modules = cap.modules()
    for name in ("Capture.bend", "capture.json"):
        (work / name).write_text(modules[name])
    (work / "CheckedRows.json").write_text(cap.rows_json())
    capture.replay_rows(work)
    raw = source.read_bytes()
    assert kernel.digest(raw) == digest
    model = subprocess.check_output([*extractor.command(len(raw)), NAME, "+89472"], input=raw)
    del raw
    (work / "Model.bend").write_bytes(model)
    return modules


def prove(data, work, companion):
    cap, meta, declarations, _, _ = companion
    modules = prepare(work, companion)
    raw = CONDITIONS.read_bytes()
    contracts = parse_contracts(raw, cap.evidence)
    (work / "Requires.bend").write_text(contracts.program())
    quote(work, declarations)
    subprocess.run([sys.executable, Path(bend.__file__), "bend", "Verify.bend", "-o", "Proof.bendtt"], cwd=work, check=True)
    kernel.kernel_check(work)
    book = (work / "Proof.bendtt").read_text()
    sig = {k: getattr(cap, k) for k in ("parameters", "results", "memory", "reference", "globals", "writer")}
    evidence = json.loads(modules["capture.json"])
    kernel.audit_tree(book, modules["Capture.bend"], evidence["functions"])
    kernel.audit_inputs(book, sig, evidence, NAME, meta)
    kernel.audit_encoding(book, data, meta)
    kernel.audit_links(book, data, meta)
    kernel.audit_scratch(book, meta["scratch_bytes"])
    contracts.audit(book, kernel.contract_nat, kernel.constructor)
    reject_changes(book, modules["Capture.bend"], evidence["functions"], raw, cap.evidence)
    terms = reference.declarations(book)
    for module, names in [("", "left right left_exact right_exact"),
                          ("DistanceLimit_3a_", "rejected empty oversized"),
                          ("Entry_3a_", "guard selected left right witness maximum empty_overflow oversized_overflow")]:
        for name in names.split():
            assert module + name.replace("_", "__") in terms, (module, name)
    print("BendTT and reference audit", reference.audit(work, book, target=True, contracts=True))
    print("Checked the complete query quote and both empty-input paths")
    print("Rejected a changed final subscript, lowercase bound and contract increment")
    diagnostic_sweep.prove(work)
    diagnostic_translation.prove(work, cap)
