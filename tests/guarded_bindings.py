"""Audit both guarded loops in the -O2 quote of cc_flat_relative_image.

Run python3 tests/guarded_bindings.py path/to/module.json. This verifies
the quoted bytes, traversal bounds and links. The whole execution law
is outside this test.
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
from guarded_flat import probe
from guarded_readers import inputs
from recursive_wasm import reject
from trusted import bend, kernel, layout, reference
from trusted.modulecheck import same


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
    same([query, helper], [2816, 2817], "pinned frame indices in cached case")
    same([entries[i]["name"] for i in (outer, inner, query, helper)],
         [FLAT, SELF, FRAME, COMPONENT], "caller and query roles")
    same(code.keys(), entries.keys(), "quoted bodies")
    same(target["layered"], [1, 2, 2, 3, 1, 2], "nested recursive calls")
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


def edited(target, module):
    """Treat the reserved memo code 3 as true instead of code 2."""
    info = target.metadata
    body = deepcopy(target.bodies[info["function_index"]])
    start, end = info["instruction_offset"], info["end_offset"]
    same(module[start:end], body.instructions, "flat body")
    old, new = (bytes.fromhex(f"20 03 41 {code} 46 21 02 0c 01") for code in ("02", "03"))
    same(body.instructions.count(old), 1, "cache comparison")
    body.instructions = body.instructions.replace(old, new)
    before = "W.Step{W.Get{3n},\n    W.Step{W.Small32{2n},\n    W.Step{W.Eq32{}"
    same(body.code.count(before), 1, "quoted cache comparison")
    body.rename(before, before.replace("Small32{2n}", "Small32{3n}"))
    return body.declaration("bad"), module[:start] + body.instructions + module[end:]


def controls(work, book, target, changed):
    # The independent kernel first checks both byte laws. Replacing just
    # the first part of the complete body must change the observed answer.
    kernel.audit_encoding(book, changed, target, "bad")
    reject("Wasm instructions differ", kernel.audit_encoding, book, changed, target)
    defs = reference.declarations(book)
    probe(work, defs, "original", {}, "read", check_encoding=False)
    probe(work, defs, "wrong memo code", {"Target_3a_code__first": "Target_3a_calleebad__first"},
          "read", check_encoding=False)


def check(path):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for file in (ROOT / "src").glob("*.bend"):
            shutil.copy(file, work)
        projected, target, module = inputs(path, work, binary=True)
        # Drop cycles from the full checked IR before elaborating the quote.
        gc.collect()
        quote, _ = target.modules(projected, manual=True)
        variant, changed = edited(target, module)
        (work / "Target.bend").write_text(quote[:quote.index("law execution:")] + variant + "\n")
        shutil.copy(ROOT / "tests" / "guarded_steps" / "FlatScanCached.bend", work / "Verify.bend")
        env = os.environ.copy()
        command = bend.command("bend", work, env)
        subprocess.run([*command, "Verify.bend", "-o", "Proof.bendtt"], cwd=work, env=env, check=True)
        kernel.kernel_check(work)
        book = (work / "Proof.bendtt").read_text()
        reference.audit(work, book, target=True, contracts=False)
        audit(work, projected, target.metadata, module, book)
        controls(work, book, target.metadata, changed)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
