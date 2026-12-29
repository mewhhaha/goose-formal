"""Audit both guarded loops in the -O2 quote of cc_flat_relative_image.

Run python3 tests/guarded_bindings.py path/to/module.json. Verify the
quoted bytes, traversal bounds and links, then check entry for arbitrary
inputs, every cache hit and a concrete miss through the full caller.
Check the exact source translation and wrapping evaluation for every
input, plus agreement with every successful checked reply. Check signed
loop exits and restarts, including all four linked reference queries.
Check the complete linked caller against wrapping source evaluation
and the compiled law for every successful exact model result.
On inputs admitted by the independent guard, derive success of the
model, the exact source and the linked Wasm with the same flag and rows.
"""
from copy import deepcopy
import gc
import json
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
from trusted import bend, contracts, kernel, layout, reference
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
    # Each edit gets its own byte proof. Admit the index at the end of
    # the table, accept reserved code 3, or mask out the new answer.
    limit = "W.Step{W.Shr64{},\n    W.Step{W.GeS64{}"
    cmp = "W.Step{W.Get{3n},\n    W.Step{W.Small32{2n},\n    W.Step{W.Eq32{}"
    store = "W.Step{W.Shl32{},\n    W.Step{W.Or32{},\n    W.Step{W.Set{4n}"
    # The earlier signed test has already excluded negative keys. The
    # unsigned strict comparison handles the zero-extended table length.
    yield edited(target, module, "past", "88 59 0b 45 0d 00 41 00 21 02 0c 01",
                 "88 56 0b 45 0d 00 41 00 21 02 0c 01", limit, limit.replace("GeS64", "Gt64"))
    yield edited(target, module, "bad", "20 03 41 02 46 21 02 0c 01", "20 03 41 03 46 21 02 0c 01",
                 cmp, cmp.replace("Small32{2n}", "Small32{3n}"))
    yield edited(target, module, "lost", "20 04 41 06 74 72 21 04", "20 04 41 06 74 71 21 04",
                 store, store.replace("Or32", "And32"))


def source_controls(work, defs, cold, fields):
    tree = (work / "Capture.bend").read_text().split("def tree() -> G.Expr:\n  ")[1].split("\n\ndef inputs(")[0]
    source, changed = "Capture_3a_tree", "Capture_3a_changed"

    def check(label, edited, goal, proof=defs):
        term = kernel.capture_term(edited, len(proof[source]))
        proof[changed] = f"{changed} : Goose_3a_Expr =\n  {term}"
        probe(work, proof, "original", {}, goal, check_encoding=False)
        probe(work, proof, label, {source: changed}, goal, check_encoding=False)

    limit = "G.Binary{S.SignedGe{}, G.Name{1n}, G.Length{G.Member{0n, 5n}}}"
    same(tree.count(limit), 1, "type index guard")
    check("past the end", tree.replace(limit, limit.replace("SignedGe", "SignedGt")),
          "FlatScanEntry_3a_prepare")

    pair = "G.Let{4n, G.Integer{6n}, body1()}"
    same(tree.count(pair), 1, "flat memo offset")
    check("other memo pair", tree.replace(pair, pair.replace("6n", "4n")), "FlatScanMemoSource_3a_prepare")

    kind = "G.Constant{0n, 8n}}, G.Let{27n,"
    same(tree.count(kind), 1, "flat struct kind")
    check("changed struct kind", tree.replace(kind, kind.replace("8n", "9n")), "FlatScanSize_3a_prepared")
    current = "G.Let{0n, G.Second{G.Name{28n}},"
    same(tree.count(current), 1, "flat size receiver")
    check("stale size receiver", tree.replace(current, "G.Let{0n, G.Name{29n},"), "FlatScanSkip_3a_prepared")

    pad = "G.NamedPower{9n, 19n}"
    same(tree.count(pad), 1, "flat padding bit")
    check("changed padding", tree.replace(pad, pad.replace("19n", "18n")), "FlatScanRegion_3a_shape")
    link = "G.Name{33n}, G.Integer{6n}"
    same(tree.count(link), 1, "flat next field")
    check("changed link", tree.replace(link, link.replace("6n", "5n")), "FlatScanRegion_3a_shape")

    frame = "G.Let{90n, G.Name{0n}, G.Let{91n,"
    same(tree.count(frame), 1, "frame receiver")
    check("stale frame receiver", tree.replace(frame, frame.replace("G.Name{0n}", "G.Second{G.Name{28n}}")),
          "FlatScanFrame_3a_prepared", fields)
    width = "G.Binary{S.Ne{}, G.First{G.Name{191n}},"
    same(tree.count(width), 1, "frame comparison")
    check("reversed frame comparison", tree.replace(width, width.replace("S.Ne", "S.Eq")),
          "FlatScanArm_3a_shape", fields)

    # Both rejecting arms clear ok. Change only the second, non-scalar
    # arm. Its stale flag is invisible in the final answer because
    # relative is still false, so check the intermediate state as well.
    clear = "G.Let{32n, G.Boolean{False{}}, G.Pair{G.Pair{G.Boolean{True{}},"
    same(tree.count(clear), 2, "guarded breaks")
    head, _, tail = tree.rpartition(clear)
    edited = head + clear.replace("G.Boolean{False{}}", "G.Name{32n}") + tail
    check("stale ok flag", edited, "FlatScanColdSource_3a_scalar", cold)


def joined(*books):
    # Keep declaration names, specializations, types and proof terms verbatim.
    result = {}
    for terms in books:
        for name, value in terms.items():
            if name in result and result[name] != value:
                raise ValueError(f"recompiled declaration differs at {name}")
            result[name] = value
    return result


# The root of FlatScanSource is already named translation. Use distinct
# public names for all four target laws in the final, self-contained book.
APPLICATIONS = (
    ("translation", "caller__translation", 3, ("translation",)),
    ("preservation", "caller__preservation", 6, ("caller__translation",)),
    ("execution", "caller__execution", 9, ("caller__linked", "wrapped")),
    ("compiled", "caller__compiled", 11, ("caller__execution", "caller__preservation")),
    ("succeeds", "succeeds", 10, ("checked", "caller__compiled")),
)


def apply_proof(proof, name, statement, origin, arguments, bind=None):
    same((name in proof, origin in proof, all(a.removeprefix("+").removeprefix("-") in proof for a in arguments)),
         (False, True, True), "proof inputs of " + name)
    local = ""
    if bind is not None:
        same(("x0" in proof, arguments.count(bind)), (False, 1), "local proof of " + name)
        local = f"!x0 = {bind}; "
        arguments = tuple("x0" if value == bind else value for value in arguments)
    proof[name] = f"{name} : {statement} =\n  {local}({origin} {' '.join(arguments)})"


def apply_law(proof, law, name, arity, arguments):
    # Use the actual type emitted for the corresponding statement. Only
    # the application is new. BendTT checks it against that closed type.
    origin = "FlatScanCorrespondence_3a_" + law
    goal = "FlatScanCorrespondence_3a_" + law.title()
    header, statement = proof[goal].split(" =\n  ")
    same(header, goal + " : *(.Q1)", "type of " + law)
    same((statement.startswith("∀"), statement.count("∀")), (True, arity), "arguments of " + law)
    apply_proof(proof, name, statement, origin, arguments)


def assembled(fields, machine, bridge):
    proof = joined(fields, machine, bridge)
    # Instantiate the two proofs at the same captured frame pair.
    # The first supplies the field requirement and the miss handler.
    # The second supplies all reached queries at that site.
    site = "+FlatScanMissEnd_3a_quoted"
    # Bind the actual miss and installation proofs. The kernel can then
    # compare the two uses of the same captured frame pair under a
    # binder, without first normalizing every instruction in that pair.
    receiver = "FlatScanClosed_3a_missed"
    apply_proof(proof, "caller__closure", f"(FlatScanTotal_3a_Closure {site})",
                "FlatScanClosure_3a_execute",
                ("-FlatScanClosure_3a_Receiver", "-FlatScanClosure_3a_Request", "-FlatScanClosure_3a_Pending",
                 "FlatScanClosure_3a_serve", receiver, "FlatScanClosure_3a_dispatch"),
                bind=receiver)
    installation = "FlatScanRawKit_3a_actual"
    apply_proof(proof, "caller__linked", "FlatScanCorrespondence_3a_Linked",
                "FlatScanTotal_3a_executed", (site, "caller__closure", installation, "pending"),
                bind=installation)
    for application in APPLICATIONS:
        apply_law(proof, *application)
    return proof


def closed(work, fields, machine, bridge, guards, complete):
    proof = assembled(fields, machine, bridge)
    book = "\n\n".join(proof.values()) + "\n"
    same(reference.declarations(book), proof, "closed flat caller book")
    (work / "Proof.bendtt").write_text(book)
    kernel.kernel_check(work)
    same((work / "Proof.bendtt").read_text(), book, "kernel input for flat caller")
    reference.audit(work, book, target=True, contracts=True)
    guards.audit(book, kernel.contract_nat, kernel.constructor)
    reject("unexpected rules definition", complete.audit, book, kernel.contract_nat, kernel.constructor)
    return proof


def caller_reach(proof):
    # Check that the input guard alone leads to the result theorem,
    # through the captured source and all the linked query proofs.
    def dependencies(root):
        pending = [root]
        seen = set(pending)
        for name in pending:
            for word in reference.TOKEN.findall(proof[name]):
                if word in proof and word not in seen:
                    pending.append(word)
                    seen.add(word)
        return seen

    seen = dependencies("succeeds")
    required = {"translation", "checked", "wrapped", "pending",
                "caller__closure", "caller__linked", "FlatScanMissEnd_3a_quoted",
                "FlatScanClosure_3a_Request", "FlatScanClosure_3a_serve", "FlatScanClosure_3a_execute",
                "FlatScanClosure_3a_dispatch", "FlatScanClosed_3a_missed",
                "FlatScanEntry_3a_linked", "FlatScanMemo_3a_linked", "FlatScanMiss_3a_other",
                "FlatScanTraps_3a_size", "FlatScanMissSize_3a_negative", "FlatScanTraps_3a_declaration",
                "FlatScanTraverse_3a_execute", "FlatScanStop_3a_shape", "FlatScanReach_3a_execute",
                "Goose_3a_eval", "Wasm_3a_enter__scan",
                "caller__translation", "caller__preservation", "caller__execution", "caller__compiled",
                "FlatScanCorrespondence_3a_succeeds", "FlatScanCorrespondence_3a_execution",
                "FlatScanDomain_3a_exact", "FlatScanTotal_3a_executed", "FlatScanTotal_3a_Supplied",
                "FlatScanRawKit_3a_actual", "FlatScanRawMachine_3a_queries", "FrameInduction_3a_induction",
                "FlatScanStore_3a_execute", "Target_3a_code", "Capture_3a_tree", "Model_3a_run"}
    same(sorted(required - seen), [], "flat caller dependencies")
    header = proof["succeeds"].split(" =\n", 1)[0]
    same((header.count("∀"), header.count("FlatScanDomain_3a_entry")), (10, 1), "flat caller premises")
    # The guard may run the selected child queries to follow their
    # returned rows. It must not test the result of the caller itself.
    results = {"FlatScanRule_3a_run", "FlatScanAccepted_3a_accepted", "Model_3a_run", "Goose_3a_eval",
               "Capture_3a_tree", "Wasm_3a_enter__scan", "Target_3a_code", "succeeds"}
    same(sorted(results & dependencies("FlatScanDomain_3a_entry")), [], "flat guard dependencies")


def caller_controls(work, proof):
    caller_reach(proof)
    # A cached false result is still an answer. Neither a rejected
    # size graph, a failed visit nor an exhausted walk may admit a miss.
    for term, law, old, new in (
        ("memo", "selected", ".True", ".False"),
        ("miss", "missed", ".False", ".True"),
        ("visit", "forward", ".False", ".True"),
        ("room", "trace", ".False", ".True"),
    ):
        name, edit = "FlatScanDomain_3a_" + term, "FlatScanDomain_3a_changed"
        theorem = "FlatScanDomain_3a_" + law
        same(proof[name].count(old), 1, "flat entry " + term)
        changed = proof[name].replace(name, edit).replace(old, new)
        probe(work, proof, "original", {}, theorem, check_encoding=False)
        probe(work, {**proof, edit: changed}, "wrong " + term, {name: edit}, theorem, check_encoding=False)

    # Reuse the independently encoded lost-write edit against the
    # setter operating on arbitrary post-scan rows and flags.
    first, lost = "Target_3a_code__first", "Target_3a_calleelost__first"
    theorem = "FlatScanStore_3a_execute"
    probe(work, proof, "original", {}, theorem, check_encoding=False)
    probe(work, proof, "lost setter", {first: lost}, theorem, check_encoding=False)

    # In the kernel input, reverse the kind or size test or set the
    # post-loop failure branch to true. Each changes one instruction.
    name, edit = "Target_3a_code__second", "Target_3a_changed__second"
    before, query, after = proof[name].partition("Target_3a_callee2797")
    same(bool(query) and query not in after, True, "flat size call")
    eq, ne = "Wasm_3a_Eq64", "Wasm_3a_Ne64"
    same(before.count(eq), 1, "flat kind test")
    same(after.partition("Wasm_3a_End")[0].count(eq), 1, "flat size test")
    front, low, tail = after.rpartition("Wasm_3a_False32")
    same((bool(low), tail.count("Wasm_3a_And32"), tail.count("Wasm_3a_Set")), (True, 1, 1),
         "flat final flag")
    for label, theorem, changed in (
        ("wrong kind", "FlatScanKind_3a_post", before.replace(eq, ne) + query + after),
        ("wrong size", "FlatScanQuery_3a_shape", before + query + after.replace(eq, ne, 1)),
        ("wrong final flag", "FlatScanStop_3a_shape", before + query + front + "Wasm_3a_True32" + tail),
    ):
        probe(work, proof, "original", {}, theorem, check_encoding=False)
        probe(work, {**proof, edit: changed.replace(name, edit)}, label, {name: edit}, theorem, check_encoding=False)

    # Both reads return a word. Substituting either column for the
    # other must break the proof at the entry to the field loop.
    theorem = "FlatScanClosed_3a_scan"
    declaration = "GuardDeclare_3a_declaration"
    first_field = "GuardDeclare_3a_first"
    probe(work, proof, "original", {}, theorem, check_encoding=False)
    probe(work, proof, "wrong declaration column", {declaration: first_field}, theorem, check_encoding=False)
    probe(work, proof, "wrong cursor column", {first_field: declaration}, theorem, check_encoding=False)


def controls(work, defs, cold, fields):
    # Change just the prefix of the complete body. Each changed body
    # has a separate byte proof in the second kernel run.
    for label, goal, proof in (("past", "FlatScanEntry_3a_check__bound", defs),
                               ("bad", "FlatScanCached_3a_read", cold),
                               ("bad", "FlatScanMemo_3a_test", defs),
                               ("lost", "check__scan", cold)):
        probe(work, proof, "original", {}, goal, check_encoding=False)
        probe(work, proof, label, {"Target_3a_code__first": f"Target_3a_callee{label}__first"},
              goal, check_encoding=False)
    # Without the copies, the caller's loop routes the inner scan
    # through W.nested. Check both boundaries separately.
    for label, goal, old, new in (
        ("missing outer visits", "shape", "FlatScanEntry_3a_attach", "FlatScanBudget_3a_direct"),
        ("missing inner visits", "empty", "Wasm_3a_bounded", "Wasm_3a_nested"),
    ):
        theorem = "FlatScanBudget_3a_" + goal
        probe(work, defs, "original", {}, theorem, check_encoding=False)
        probe(work, defs, label, {old: new}, theorem, check_encoding=False)
    # A signed <= at the loop header loses field zero. Change only
    # the quoted instruction in the kernel input. The schedule and
    # the proof of the signed test stay fixed.
    second, changed = "Target_3a_code__second", "Target_3a_early__exit"
    same(defs[second].count("Wasm_3a_LtS32"), 1, "flat cursor test")
    edited = defs[second].replace(second, changed).replace("Wasm_3a_LtS32", "Wasm_3a_LeS32")
    theorem = "FlatScanReach_3a_actual"
    probe(work, defs, "original", {}, theorem, check_encoding=False)
    probe(work, {**defs, changed: edited}, "skip field zero", {second: changed}, theorem, check_encoding=False)
    # Redirect the substitution of the image body to the fixed
    # storage call. Keep the actual linked body unchanged.
    theorem = "FlatScanRawBodies_3a_shape"
    probe(work, defs, "original", {}, theorem, check_encoding=False)
    probe(work, defs, "wrong image call", {"Target_3a_cc__image__type__index": "Target_3a_target2834"},
          theorem, check_encoding=False)
    # Reverse only the final comparison in the linked frame arm.
    head, call, tail = defs[second].partition("Target_3a_callee2816")
    same(bool(call), True, "flat frame call")
    same(tail.count("Wasm_3a_Ne64"), 1, "flat frame comparison")
    edited = head.replace(second, changed) + call + tail.replace("Wasm_3a_Ne64", "Wasm_3a_Eq64")
    theorem = "FlatScanRawFrame_3a_compared"
    probe(work, defs, "original", {}, theorem, check_encoding=False)
    probe(work, {**defs, changed: edited}, "wrong frame test", {second: changed}, theorem, check_encoding=False)
    source_controls(work, defs, cold, fields)


def verify(work, quote, guards=None):
    (work / "Target.bend").write_text(quote)
    if guards is not None:
        (work / "Requires.bend").write_text(guards.program())
    env = os.environ.copy()
    command = bend.command("bend", work, env)
    subprocess.run([*command, "Verify.bend", "-o", "Proof.bendtt"], cwd=work, env=env, check=True)
    kernel.kernel_check(work)
    book = (work / "Proof.bendtt").read_text()
    reference.audit(work, book, target=True, contracts=guards is not None)
    if guards is not None:
        guards.audit(book, kernel.contract_nat, kernel.constructor)
    return book


def executable(quote):
    # Keep every code definition, including the split continuation
    # helpers, ABI, receiver mutability and link parameters.
    # Check the encoding and structural laws separately so Bend
    # can release their byte lists.
    types = (" -> Bool:", " -> W.Code:", " -> W.Locals:", " -> W.Immediate:", " -> List<&2,W.Immediate>:")
    parts = (part.strip() for part in quote.split("\n\n"))
    return "\n\n".join(part for part in parts
                       if part.startswith("import ") or part.partition("\n")[0].endswith(types)) + "\n"


def quotes(laws, edits):
    # Both byte checks retain every executable entry. Compare the
    # extracted sources first and the compiled terms after checking.
    original = laws + "\n" + executable(edits)
    changed = executable(laws) + "\n" + edits
    code = executable(original)
    same(executable(changed), code, "flat executable declarations")
    return original, changed, code


def shared(encoded, execution):
    # Check the kernel terms, including their types, opaque flags and
    # all transitive dependencies. The execution must use the very same
    # original and edited bodies, capture and model as the byte proofs.
    pending = [name for name in execution if name.startswith(("Target_3a_", "Capture_3a_", "Model_3a_"))]
    seen = set(pending)
    for root in ("Target_3a_code", "Target_3a_image__mutable", "Capture_3a_tree", "Model_3a_run"):
        if root not in seen:
            raise ValueError(f"missing executable declaration {root}")
    for name in pending:
        if encoded.get(name) != execution[name]:
            raise ValueError(f"recompiled declaration differs at {name}")
        for word in reference.TOKEN.findall(execution[name]):
            if word in execution and word not in seen:
                pending.append(word)
                seen.add(word)
    print("Matched", len(seen), "kernel declarations across the two proofs", flush=True)


def frame_guards(source):
    # The frame proof enforces its nested calls inside the frame body.
    # FlatScanRule.frame checks the frame's own graph at the call site.
    raw = (ROOT / "examples/memo/frame_size/conditions.json").read_bytes()
    complete = contracts.parse_contracts(raw, source)
    rules = json.loads(raw, object_pairs_hook=contracts.unique_keys)
    inner = [rule for rule in rules if rule["function"] != FRAME]
    nested = contracts.parse_contracts(json.dumps(inner).encode(), source)
    calls = complete.scope["calls"]
    same([q["index"] for q in calls if q["function"] == FRAME], [12], "flat frame call")
    same(nested.scope["calls"], [q for q in calls if q["function"] != FRAME], "inner frame contracts")
    return complete, nested


def execute(work, code, source):
    steps = ROOT / "tests" / "guarded_steps"
    for name in ("Cached", "Rule", "ColdSource", "Entry", "MemoSource", "Memo", "MemoChecks",
                 "Size", "Write", "Skip", "Syntax", "Fold", "Field", "Visit", "Walk", "Region",
                 "Plain", "Wrap", "Stable", "PlainWrap", "Wrapped", "SkipChecks", "Classify",
                 "Budget", "Outer", "Restarted", "SignedGate", "Reach",
                 "Flow", "Gate", "Path", "Step", "Calls",
                 "RawAlias", "RawAnswers", "RawBodies", "RawBound", "RawCut", "RawFlow", "RawFrame",
                 "RawIndex", "RawInvoke", "RawKind", "RawLink", "RawMove", "RawPending", "RawPrefix",
                 "RawQuery", "RawRegion", "RawReport", "RawRoute", "RawSimple", "RawSplit",
                 "RawSupply", "RawSwitch", "RawTable", "RawTurn", "RawVisit",
                 "RawKit", "RawMachine",
                 "Bare", "Store", "Kind", "Query", "Miss", "MissSize", "MissEnd",
                 "Declare", "Begin", "Stop", "Fields", "Traps", "Traverse", "Closed",
                 "RawServed", "Closure", "Source", "Total", "Domain",
                 "Accepted", "Hits", "SourceCases", "Arguments", "Image", "Fixed", "Width", "Frame",
                 "Arm", "ArmAdmission", "ArmBridge", "ArmChecked", "ArmChildren", "ArmComplete",
                 "ArmContract", "ArmCount", "ArmMode", "ArmPlain", "ArmRegion", "ArmSelected",
                 "ArmTrace", "ArmWalk", "ArmWrapped", "ArmWrite", "ArmFailed", "ArmFault",
                 "ArmReplies", "BadDeclaration", "BadKey", "BadSize", "PlainCases", "Translate"):
        shutil.copy(steps / f"FlatScan{name}.bend", work)
    shutil.copy(steps / "ScanFlow.bend", work)
    shutil.copy(steps / "FlatScanLoopTarget.bend", work / "FlatScanTarget.bend")
    shutil.copy(steps / "FlatScanBindings.bend", work / "BINDINGS.bend")

    def run(file, guards=None, qualified=False):
        if qualified:
            # Give the bridge its own namespace. As in every earlier
            # book, importing Target first fixes specialization order.
            shutil.copy(steps / file, work)
            (work / "Verify.bend").write_text(
                f"import Base\nimport ./Target.bend as T\nimport ./{file} as C\n"
                "import ./FlatScanTotal.bend as S\nimport ./FlatScanClosure.bend as J\n")
        else:
            shutil.copy(steps / file, work / "Verify.bend")
        book = verify(work, code, guards)
        if guards is not None:
            reject("unexpected rules definition", complete.audit, book, kernel.contract_nat, kernel.constructor)
        proof = reference.declarations(book)
        for name in ("Bindings.bendtt", "Edits.bendtt"):
            shared(reference.declarations((work / name).read_text()), proof)
        return proof

    complete, nested = frame_guards(source)
    cold = run("FlatScanCold.bend")
    execution = run("FlatScanEntryChecks.bend")
    fields = run("FlatScanSource.bend", nested)
    machine = run("FlatScanRawServed.bend")
    encoded = reference.declarations((work / "Bindings.bendtt").read_text())
    name, edit = "Target_3a_code__first", "Target_3a_calleebad__first"
    wrong = {**execution, name: execution[edit].replace(edit, name)}
    reject("recompiled declaration differs at " + name, shared, encoded, wrong)
    # A dependency changed behind an unchanged target term.
    name = "Wasm_3a_Code"
    wrong = {**execution, name: "opaque " + execution[name]}
    reject("recompiled declaration differs at " + name, shared, encoded, wrong)
    wrong = execution.copy()
    del wrong["Model_3a_run"]
    reject("missing executable declaration Model_3a_run", shared, encoded, wrong)
    # The outer query owns the revised receiver. Dropping the
    # mutable flag would change the initial image-search state.
    name = "Target_3a_image__mutable"
    same(machine[name].count(".True"), 1, "flat image receiver")
    wrong = {**machine, name: machine[name].replace(".True", ".False")}
    reject("recompiled declaration differs at " + name, shared, encoded, wrong)
    # The frame query and helper have the same type. Check the two
    # call targets against their individual named indices.
    theorem = "FlatScanRawKit_3a_identify"
    probe(work, machine, "original", {}, theorem, check_encoding=False)
    probe(work, machine, "wrong frame helper", {"Target_3a_helper": "Target_3a_target2816"},
          theorem, check_encoding=False)
    # The helper is a callee here. Marking it as the checked
    # function would put a back-reference in the wrong body.
    name, edit = "BINDINGS_3a_helper__checked", "BINDINGS_3a_changed"
    same(machine[name].count(".False"), 1, "flat helper mode")
    changed = machine[name].replace(name, edit).replace(".False", ".True")
    theorem = "FrameLinked_3a_helped"
    probe(work, machine, "original", {}, theorem, check_encoding=False)
    probe(work, {**machine, edit: changed}, "wrong helper mode", {name: edit}, theorem, check_encoding=False)
    # The source controls insert a changed tree. Preserve the original
    # export for the final kernel check of all three proofs together.
    controls(work, execution, cold, fields.copy())
    del encoded, wrong, cold, execution
    name = "Wasm_3a_Code"
    reject("recompiled declaration differs at " + name, joined, fields, {name: "opaque " + machine[name]})
    bridge = run("FlatScanCorrespondence.bend", nested, qualified=True)
    caller = closed(work, fields, machine, bridge, nested, complete)
    for name in ("Bindings.bendtt", "Edits.bendtt"):
        shared(reference.declarations((work / name).read_text()), caller)
    caller_controls(work, caller)


def check(path):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for file in (ROOT / "src").glob("*.bend"):
            shutil.copy(file, work)
        projected, target, module = inputs(path, work, binary=True)
        # Drop cycles from the full checked IR before elaborating the quote.
        gc.collect()
        quote, finish = target.modules(projected, manual=True)
        (limit, past), (bad, changed), (lost, missing) = variants(target, module)
        laws, goals = quote.split("law execution:", 1)
        execution, compiled = goals.split("law compiled:", 1)
        for goal in (execution, compiled, finish):
            same(goal.count("W.enter_scan("), 1, "updating scan runner")
        # Compare all four law statements. Render the generated "for"
        # binders as function types and qualify the imported target.
        proof = (ROOT / "tests/guarded_steps/FlatScanCorrespondence.bend").read_text()

        def statement(law, expected):
            actual = proof.split(f"def {law.title()}() -> Type:\n", 1)[1].split("\n\n", 1)[0]
            lines = (line.strip() for line in expected.splitlines())
            text = " ".join("@" + line[4:] + " ->" if line.startswith("for ") else line for line in lines)
            same(actual.split(), text.split(), f"flat {law} law")

        source = projected.modules(manual_translation=True)["Verify.bend"]
        for law in ("translation", "preservation"):
            statement(law, source.split(f"law {law}:", 1)[1].split(f"def {law}(", 1)[0])
        args = "p0, p1, p2, record, data0, header0, data1, header1"
        call = projected.machine("", args, target.metadata)
        linked = projected.machine("T.", args, target.metadata)
        for law, text in (("execution", execution), ("compiled", compiled)):
            same(text.count(call), 1, f"flat {law} call")
            statement(law, text.replace(call, linked))
        edits = "\n\n".join((limit, bad, lost)) + "\n"
        original, mutations, code = quotes(laws, edits)
        (work / "Verify.bend").write_text("import Base\nimport ./Target.bend as T\n")
        book = verify(work, original)
        audit(work, projected, target.metadata, module, book)
        variants_by_name = (("past", past), ("bad", changed), ("lost", missing))
        for _, edited in variants_by_name:
            reject("Wasm instructions differ", kernel.audit_encoding, book, edited, target.metadata)
        (work / "Proof.bendtt").rename(work / "Bindings.bendtt")
        del book
        book = verify(work, mutations)
        for label, edited in variants_by_name:
            kernel.audit_encoding(book, edited, target.metadata, label)
        (work / "Proof.bendtt").rename(work / "Edits.bendtt")
        del book
        execute(work, code, projected.evidence)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
