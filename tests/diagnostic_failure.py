"""Both code generators choose a token, then hand the error to diagnose."""
import json

from changes import reached, tell_apart
from diagnostic_call import RESOLVER, altered
import proof_machine as pm
from trusted import capture, kernel, syntax, wasm

NAMES = ("cg_fail", "cc_fail")


def controls(root, cap, sources):
    """The two independent bounds and the reporter's three arguments are live."""
    ir = {k: {row["id"]: dict(row) for row in cap.checked_rows[k]} for k in capture.TABLES}
    ir["pointer_bytes"] = cap.checked_rows["pointer_bytes"]
    assert capture.capture_root(ir, root).modules() == cap.modules()
    nodes = ir["nodes"]
    initial = nodes[nodes[nodes[root]["right"]]["first"]]
    branch = nodes[initial["next"]]
    guard = nodes[branch["left"]]
    low, high = nodes[guard["left"]], nodes[guard["right"]]
    change = nodes[nodes[branch["right"]]["first"]]
    field = nodes[change["right"]]
    call = nodes[branch["next"]]
    owner = nodes[call["first"]]
    token = nodes[owner["next"]]
    message = nodes[token["next"]]
    tell_apart(ir, root, cap, [
        (nodes[nodes[initial["right"]]["left"]], "integer", 2),
        (low, "integer", 40), (high, "integer", 41),
        (field, "symbol", -1), (call, "symbol", -1),
        (owner, "symbol", token["symbol"]), (token, "symbol", nodes[low["left"]]["symbol"]),
        (message, "symbol", owner["symbol"]),
    ])
    # Keeping the names and source locations while editing the operator
    # must still invalidate the checked-source comparison.
    op = ir["tokens"][high["token"]]
    with altered(high, "integer", 40), altered(op, "kind", 40), altered(op, "text", ">"):
        other = capture.capture_root(ir, root)
        assert other.modules()["Capture.bend"] != cap.modules()["Capture.bend"]
        try:
            syntax.check_syntax(other.evidence, other.checked_rows, sources)
        except ValueError as exc:
            assert str(exc).startswith("source check: token at ") and "differs from source" in str(exc), exc
        else:
            raise AssertionError("accepted stale node bound")


def origins(ir, roots, indices, diagnose):
    scripts, ids, captures = set(), [], []
    for name in NAMES:
        root = roots(name)
        cap = capture.capture_root(ir, root)
        sources = syntax.collect(cap.checked_rows, ir["sources"])
        syntax.check_syntax(cap.evidence, cap.checked_rows, sources)
        controls(root, cap, sources)
        assert (cap.report, cap.reporter) == (diagnose, "diagnose")
        assert cap.evidence["function"] == name
        field, = cap.projected["observed"]
        assert (field["name"], field["offset"], field["ordinal"]) == ("nodes", 16, 4)
        table = field["table"]
        assert (table["mode"], table["stride"]) == ("dynamic", 64)
        assert table["columns"] == [dict(name="token", ordinal=3, offset=20, type=4)]
        scripts.add(cap.modules()["Capture.bend"])
        captures.append(cap)
        ids.append(indices[root])
    source, = scripts
    assert len(set(ids)) == 2
    return source, ids, captures


def parts(body):
    top, = pm.sequence(pm.parse(body.code))
    assert top[0] == "W.Block"
    items = pm.sequence(top[1][0])
    _, _, (block, args), *push = items
    assert block == "W.Block" and len(push) == 4 and push[-1][0] == "W.Call"
    read = pm.sequence(args[0])
    at, = [i + 1 for i, (head, arg) in enumerate(read)
           if head == "W.Step" and pm.show(arg[0]).startswith("W.BrIf{")]
    return {"init": items[:2], "guard": read[:at], "found": read[at:], "send": push[:3]}


def quotes(module, ids, diagnose, bodies, linked):
    branches, chunks, meta = [], [], []
    for index in ids:
        reader, abi, info = module.body(index)
        assert abi == (bytes([127, 126, 126]), b"") and info["local_groups"] == [[3, "i64"], [1, "i32"]]
        # The two inaccessible segmented arms are DeadCall instructions.
        body = linked(reader, bodies)
        assert body.code.count("W.DeadCall{") == body.code.count("W.DeadCall{" + wasm.groups(3071)) == 2
        assert body.calls.count([diagnose, 3]) == 1
        bodies[index] = 3, body
        chunks.append(body.declaration(index))
        branches.append({name: pm.body(code, "W.End{}").replace("Target.", "") for name, code in parts(body).items()})
        meta.append(info)
    extra = f"""
def callee{diagnose}() -> W.Code:
  code()

{chunks[0]}

{chunks[1]}

def failure(c: Bool) -> W.Code:
  Bool.pick(W.Code,c,callee{ids[1]}(),callee{ids[0]}())

def diagnose() -> W.Immediate:
  {wasm.groups(diagnose)}
"""
    for part in branches[0]:
        left, right = branches[0][part], branches[1][part]
        if part in ("init", "send"):
            assert left == right
            extra += f"\ndef fail_{part}() -> W.Code:\n  {left}\n"
        else:
            extra += f"\ndef fail_{part}(c: Bool) -> W.Code:\n  Bool.pick(W.Code,c,{right},{left})\n"
    return extra, meta


def check_captures(proof, captures, root="FailureSource_3a_"):
    # The formatter already owns the Capture module. Feed the two
    # compiled caller declarations to the ordinary capture audits under
    # the expected namespace. Both right hand sides are left untouched.
    terms = [v for k, v in proof.items() if k.startswith(root)]
    assert len(terms) == 2 and all(t.count(root) == 1 for t in terms)
    quoted = "\n" + "\n\n".join(t.replace(root, "Capture_3a_", 1) for t in terms) + "\n"
    for cap in captures:
        modules = cap.modules()
        entry = json.loads(modules["capture.json"])
        signature = {name: getattr(cap, name)
                     for name in ("parameters", "results", "memory", "reference", "globals", "writer", "projected",
                                  "report", "emission")}
        if "written" in (cap.emission or {}):
            signature["written"] = cap.record_positions[cap.written]
        kernel.audit_tree(quoted, modules["Capture.bend"], entry["functions"])
        kernel.audit_inputs(quoted, signature, entry, entry["function"], None)


def audit(proof, book, raw, captures, entry):
    check_captures(proof, captures)
    diagnose = entry["function_index"]
    name = f"Target_3a_callee{diagnose}"
    assert proof[name] == f"{name} : Wasm_3a_Code =\n  Target_3a_code"
    index = kernel.constructor("Wasm_3a_Groups", kernel.nat(diagnose & 127), kernel.nat(diagnose >> 7))
    assert proof["Target_3a_diagnose"] == f"Target_3a_diagnose : Wasm_3a_Immediate =\n  {index}"
    assert proof["CallerTarget_3a_code"] == "CallerTarget_3a_code : Wasm_3a_Code =\n  Target_3a_code"
    split = reached(proof, ["DiagnosticFailure_3a_split"])
    for caller in entry["callers"]:
        i = caller["function_index"]
        assert f"Target_3a_callee{i}" in split
        functions = {}
        kernel.audit_encoding(book, raw, caller, i, functions)
        assert functions[i][1] == {("callee", RESOLVER), ("callee", diagnose)}
    shared = {
        "DiagnosticFailure_3a_entered", "DiagnosticFailure_3a_received", "DiagnosticFailure_3a_delivered",
        "DiagnosticFailure_3a_passed", "DiagnosticFailure_3a_tested", "DiagnosticFailure_3a_found",
        "DiagnosticFailure_3a_source", "FailureSource_3a_tree", "FailureSource_3a_inputs",
        "DiagnosticPositive_3a_entered", "DiagnosticCall_3a_passed", "Record_3a_recorded",
    }
    for path, tail in (
        ("recorded", {"DiagnosticMessage_3a_recorded"}),
        ("quiet", {"DiagnosticSites_3a_recorded"}),
        ("formatted", {"DiagnosticFirstNote_3a_recorded", "DiagnosticSpelling_3a_rendered", "LocationEntry_3a_exact"}),
    ):
        assert shared | tail <= reached(proof, ["DiagnosticFailure_3a_" + path])


def reject_bytes(book, raw, entry):
    """Both optimized callers must be present in the exact quoted form."""
    for caller in entry["callers"]:
        start, i = caller["instruction_offset"], caller["function_index"]
        for at, original, changed in (
            (3, 0x7f, 0x7e), (12, 0x59, 0x55), (72, 0x53, 0x54),
            (145, 6, 5), (155, 20, 16), (170, 0xac, 0xad), (177, 3, 1),
            (181, 0x86, 0x88),
        ):
            edited = bytearray(raw)
            assert edited[start + at] == original
            edited[start + at] = changed
            try:
                kernel.audit_encoding(book, edited, caller, i)
            except ValueError as exc:
                assert str(exc) == "Wasm instructions differ from the BendTT encoding theorem", exc
            else:
                raise AssertionError(f"accepted edited caller {i} at {at}")


def reject_steps(proof, baseline, reject):
    """Keep the original goals while changing the data in one arm."""
    for law, edits in (
        ("source", (("FailureSource_3a_tree", ".Semantics_3a_SignedGe", ".Semantics_3a_SignedGt"),)),
        ("tested", (("Target_3a_fail__guard", ".Wasm_3a_LtS64", ".Wasm_3a_Lt64"),
                    ("Target_3a_fail__guard", ".Wasm_3a_GeS64", ".Wasm_3a_GtS64"))),
        ("found", (("Target_3a_fail__found", ".Wasm_3a_ExtendS32", ".Wasm_3a_Extend32"),)),
        ("dispatch", (("Target_3a_fail__send", f"(.Wasm_3a_Get, ({kernel.nat(3)},",
                       f"(.Wasm_3a_Get, ({kernel.nat(1)},"),)),
    ):
        goal = "DiagnosticFailure_3a_" + law
        baseline(goal)
        for piece, old, new in edits:
            wrong = proof[piece].replace(old, new, 1)
            reject(goal, piece, wrong, new)
