"""Audit both guarded loops in the -O2 quote of cc_flat_relative_image.

Run python3 tests/guarded_bindings.py path/to/module.json. Verify the
quoted bytes, traversal bounds and links, then check a memo hit and a
miss through the complete caller. The general execution law remains open.
"""
from copy import deepcopy
import gc
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from guarded_dependencies import FLAT, FRAME, COMPONENT, ROOT, SELF
from guarded_flat import CHANGES, probe
from guarded_readers import inputs
from recursive_wasm import reject
from trusted import bend, kernel, layout, reference
from trusted.modulecheck import same


def transfers(book, module, target):
    # All mutations are stack-valid, preserving offsets and the number
    # of loops. The frame helper has the same signature as the query.
    index, frame = target["entry_scan"], target["entered"]["index"]
    start, end = target["instruction_offset"], target["end_offset"]
    bad_branch = "unexpected updating scan branches"
    for offset, old, new, why in (
        (714, "20 05", "20 06", bad_branch),          # test the relative flag
        (718, "48", "49", "signed field loop"),       # unsigned cursor
        (830, "21 05", "21 06", bad_branch),          # leave the cursor stale
        (872, "0c 01", "0c 02", bad_branch),          # padding breaks
        (1208, "10 80 16", "10 81 16", bad_branch),   # wrong frame entry
        (1361, "0c 04", "0c 03", bad_branch),         # reference continues
        (1435, *CHANGES["early"], "unexpected control transfer"),  # return before setter
        (1441, "0c 03", "0c 02", bad_branch),         # scalar continues
        (1445, "0c 00", "0c 01", "missing final scan backedge"),
    ):
        pos = start + offset
        patch = bytes.fromhex(new)
        same(module[pos:pos + len(patch)], bytes.fromhex(old), f"scan instruction at {offset}")
        changed = module[:pos] + patch + module[pos + len(patch):]
        layout.layout(changed).body(index)
        reject(why, layout.updating_scan, changed[start:end], frame)
        reject(why, kernel.audit_links, book, changed, target)
    print("Rejected malformed loop transfers and misplaced frame entry", flush=True)


def audit(work, projected, target, module, book):
    source = projected.evidence
    functions = source["functions"]
    main = functions[0]
    signature = {**main, "parameters": projected.parameters, "memory": projected.memory}
    layout.audit_layout(module, target, functions)
    kernel.audit_tree(book, (work / "Capture.bend").read_text(), functions)
    kernel.audit_inputs(book, signature, source, FLAT, target)
    code = {}
    kernel.audit_encoding(book, module, target, functions=code)
    kernel.audit_links(book, module, target, functions=code)
    kernel.audit_profile(module, target, code, signature)
    kernel.audit_scratch(book, target.get("scratch_bytes", 0))

    entries = {item["function_index"]: item for item in [target, *target["callees"]]}
    outer, inner = target["entry_scan"], target["scan"]
    helper, query = target["helper"], target["entered"]["index"]
    same([query, helper], [2816, 2817], "pinned frame indices in scan cases")
    same([entries[i]["name"] for i in (outer, inner, query, helper)],
         [FLAT, SELF, FRAME, COMPONENT], "caller and query roles")
    same(code.keys(), entries.keys(), "quoted bodies")
    same(target["layered"], [1, 2, 2, 3, 1, 2], "nested recursive calls")
    transfers(book, module, target)
    reject("invalid updating scan", kernel.audit_links, book, module, {**target, "entered": None})
    for wrong in (inner, helper):
        reject("invalid entry", kernel.audit_links, book, module,
               {**target, "entered": {**target["entered"], "index": wrong}})
    print("Verified both guarded loops and", len(entries), "function bodies", flush=True)

    for name in ("entry_scan", "scan"):
        # A looping callee cannot justify the outer traversal, or vice versa.
        swapped = {**target, name: inner if name == "entry_scan" else outer}
        reject("saved scan differs", layout.audit_layout, module, swapped, functions)
        reject("invalid updating scan", kernel.audit_links, book, module, swapped)
        missing = {k: v for k, v in target.items() if k != name}
        reject("unexpected guarded scan", layout.audit_layout, module, missing, functions)
        why = "invalid tail query" if name == "entry_scan" else "invalid updating scan"
        reject(why, kernel.audit_links, book, module, missing)
        label = "Target_3a_" + name.replace("_", "__") + "__loop :"
        same(book.count(label), 1, label)
        reject("missing guarded scan loop", kernel.audit_links, book.replace(label, "other :"), module, target)
        start = entries[target[name]]["instruction_offset"]
        changed = module[:start] + bytes([module[start] ^ 1]) + module[start+1:]
        check = kernel.audit_encoding if name == "entry_scan" else kernel.audit_links
        reject("Wasm instructions differ", check, book, changed, target)

    for scan in (f for f in functions if "guarded_scan" in f):
        bad = {**scan, "guarded_scan": {**scan["guarded_scan"], "state": scan["slots"][0]}}
        reject("invalid guarded scan locals", layout.audit_layout, module, target,
               [bad if f is scan else f for f in functions])
        bad = {**scan, "revision": scan["walk"][1]}
        reject("guarded scan receiver", layout.audit_layout, module, target,
               [bad if f is scan else f for f in functions])

    # The outer result is Boolean. Neither member of the pair can change
    # its result type, even if its parameter types still agree with the caller.
    reject("invalid tail query", kernel.audit_links, book, module, {**target, "results": ["i64"]})
    for i in (helper, query):
        reject("invalid updating scan", kernel.audit_links, book, module, {**target, "scan": i})
    for i, why in ((helper, "invalid helper"), (query, "invalid entry")):
        wrong = [{**entry, "results": ["bool"]} if entry["function_index"] == i else entry
                 for entry in target["callees"]]
        reject(why, kernel.audit_links, book, module, {**target, "callees": wrong})
    reject("wrong caller", kernel.audit_inputs, book, signature, source, FLAT,
           {k: v for k, v in target.items() if k != "entry_scan"})
    print("Rejected changed loops, signatures, table roles, local bindings and bytes")


def edited(target, module, label, old, new, before, after):
    info = target.metadata
    body = deepcopy(target.bodies[info["function_index"]])
    start, end = info["instruction_offset"], info["end_offset"]
    same(module[start:end], body.instructions, "flat body")
    old, new = bytes.fromhex(old), bytes.fromhex(new)
    same(len(old), len(new), "patch size")
    same(body.instructions.count(old), 1, label)
    body.instructions = body.instructions.replace(old, new)
    same(body.code.count(before), 1, "quoted " + label)
    body.rename(before, after)
    changed = module[:start] + body.instructions + module[end:]
    layout.layout(changed).body(info["function_index"])
    return body.declaration(label), changed


def variants(target, module):
    # First accept reserved memo code 3 instead of 2. Then, separately,
    # mask out the new answer and unrelated bits instead of merging them.
    cmp = "W.Step{W.Get{3n},\n    W.Step{W.Small32{2n},\n    W.Step{W.Eq32{}"
    store = "W.Step{W.Shl32{},\n    W.Step{W.Or32{},\n    W.Step{W.Set{4n}"
    yield edited(target, module, "bad", "20 03 41 02 46 21 02 0c 01", "20 03 41 03 46 21 02 0c 01",
                 cmp, cmp.replace("Small32{2n}", "Small32{3n}"))
    yield edited(target, module, "lost", "20 04 41 06 74 72 21 04", "20 04 41 06 74 71 21 04",
                 store, store.replace("Or32", "And32"))


def stale_flag(work, defs):
    # Both rejecting arms clear ok. Change only the second, non-scalar
    # arm. Its stale flag is invisible in the final answer because
    # relative is still false, so check the intermediate state as well.
    tree = (work / "Capture.bend").read_text().split("def tree() -> G.Expr:\n  ")[1].split("\n\ndef inputs(")[0]
    clear = "G.Let{32n, G.Boolean{False{}}, G.Pair{G.Pair{G.Boolean{True{}},"
    same(tree.count(clear), 2, "guarded breaks")
    head, _, tail = tree.rpartition(clear)
    edited = head + clear.replace("G.Boolean{False{}}", "G.Name{32n}") + tail
    source, stale = "Capture_3a_tree", "Capture_3a_stale"
    term = kernel.capture_term(edited, len(defs[source]))
    defs[stale] = f"{stale} : Goose_3a_Expr =\n  {term}"
    goal = "FlatScanColdSource_3a_scalar"
    probe(work, defs, "original", {}, goal, check_encoding=False)
    probe(work, defs, "stale ok flag", {source: stale}, goal, check_encoding=False)


def controls(work, book, target, changed, lost):
    # The independent kernel first checks all three byte laws. Replacing
    # just the prefix of the complete body must change the observed answer.
    defs = reference.declarations(book)
    for label, module, goal in (("bad", changed, "FlatScanCached_3a_read"), ("lost", lost, "check__scan")):
        kernel.audit_encoding(book, module, target, label)
        reject("Wasm instructions differ", kernel.audit_encoding, book, module, target)
        probe(work, defs, "original", {}, goal, check_encoding=False)
        probe(work, defs, label, {"Target_3a_code__first": f"Target_3a_callee{label}__first"},
              goal, check_encoding=False)
    stale_flag(work, defs)


def check(path):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for file in (ROOT / "src").glob("*.bend"):
            shutil.copy(file, work)
        projected, target, module = inputs(path, work, binary=True)
        # Drop cycles from the full checked IR before elaborating the quote.
        gc.collect()
        quote, finish = target.modules(projected, manual=True)
        (bad, changed), (lost, missing) = variants(target, module)
        laws, goals = quote.split("law execution:", 1)
        execution, compiled = goals.split("law compiled:", 1)
        for goal in (execution, compiled, finish):
            same(goal.count("W.enter_scan("), 1, "updating scan runner")
        (work / "Target.bend").write_text(laws + bad + "\n\n" + lost + "\n")
        steps = ROOT / "tests" / "guarded_steps"
        for name in ("FlatScanCached.bend", "FlatScanRule.bend", "FlatScanColdSource.bend"):
            shutil.copy(steps / name, work)
        shutil.copy(steps / "FlatScanCold.bend", work / "Verify.bend")
        env = os.environ.copy()
        command = bend.command("bend", work, env)
        subprocess.run([*command, "Verify.bend", "-o", "Proof.bendtt"], cwd=work, env=env, check=True)
        kernel.kernel_check(work)
        book = (work / "Proof.bendtt").read_text()
        reference.audit(work, book, target=True, contracts=False)
        audit(work, projected, target.metadata, module, book)
        controls(work, book, target.metadata, changed, missing)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
