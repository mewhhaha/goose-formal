"""Check a caller of a nested search, with its own guards and its own entry condition."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from trusted import capture, kernel

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from nested_calls import ROOT, answer


def fixture():
    """Run small programs that enter a search directly, through a helper and after a loop."""
    with tempfile.TemporaryDirectory() as work:
        for file in (ROOT / "src").glob("*.bend"):
            shutil.copy(file, work)
        shutil.copy(Path(__file__).with_suffix(".bend"), Path(work) / "Entry.bend")
        run = subprocess.run(["bend", "Entry.bend"], capture_output=True, text=True, cwd=work)
        assert run.returncode == 0 and "ALL PROOFS CHECK" in run.stdout, (run.stdout + run.stderr)[-1000:]


def examples(folder):
    """Each guard, the owner's own row and the tables that the condition rejects."""
    end = None
    link = lambda n: "Z.mask(32n)" if n is None else f"{n}n"
    wide = lambda n: "Z.mask(64n)" if n is None else f"{n}n"
    table = lambda rows, cell: "[" + ",".join("[" + ",".join(map(cell, row)) + "]" for row in rows) + "]"

    def node(kind, symbol=0, first=end, left=end, right=end, third=end):
        return [0, 0, kind, 0, first, 0, end, left, right, third, 0, symbol]

    # The type and flags of a symbol are its cells 1 and 5.
    symbol = lambda ty=0, flags=0: [0, ty, 0, 0, 0, flags]
    name, variable = node(17), node(10)

    def case(nodes, value, allowed=True, types=((1,),), symbols=(symbol(),), expression=0, owner=1):
        args = (table(nodes, link), table(types, wide), table(symbols, wide), wide(expression), wide(owner))
        return ",".join(args), allowed, answer(value)

    # A full search below the owner takes too long here. Every case in this
    # list ends at the owner's row or before the search.
    sys.setrecursionlimit(20000)
    check_examples(folder, [
        case([name, variable], True),
        case([name, node(3)], False),
        case([name, variable], False, owner=end),
        case([node(17, 1), node(10, 1)], True, symbols=(symbol(9), symbol())),
        case([variable, variable], False),
        case([node(17, end), variable], False),
        case([name, variable], False, symbols=(symbol(end),)),
        case([name, variable], False, types=((7,),)),
        *[case([name, variable], flags in (0, 1, 8), symbols=(symbol(0, flags),)) for flags in (0, 1, 2, 4, 6, 8)],
        # Only a name needs its symbol and type.
        case([variable, variable], False, symbols=(), types=()),
        case([name, variable], None, False, symbols=()),
        case([name, variable], None, False, types=()),
        case([node(17, 1), variable], None, False),
        case([name, variable], None, False, expression=2),
        case([], None, False, owner=end),
        # The condition needs an owner and child lists even if a guard returns first.
        case([variable, variable], False, False, owner=2),
        case([variable, node(10, left=5)], False, False),
        case([name, variable], None, False, owner=2),
    ], evaluate=True)


def runner(folder, record, source):
    """The execution statement and the audits name the search, its arity, cutoff and leaves."""
    proof = (folder / "Proof.bendtt").read_text()
    rules = kernel.read_contracts(folder / "contracts.json", source.evidence)
    functions = source.evidence["functions"]
    root, search = functions
    assert capture.nested_entry(functions) is search
    plan = {**search["nest"], "params": search["params"]}
    target = record["wasm"]
    index, = target["nested"]
    assert target["nested_calls"] == 4 and target["calls"].count([index, 4]) == 5

    def statement(book=proof, nest=plan, meta=target):
        kernel.exact_checks(book, record["signature"], meta, rules, None, capture.walk_parameter(root), None, False, nest)

    signature = {**root, "parameters": source.parameters, "memory": source.memory}

    def inputs(meta=target, entry=search):
        kernel.audit_inputs(proof, signature, {**source.evidence, "functions": [root, entry]}, root["function"], meta)

    links = lambda book=proof, meta=target: kernel.audit_links(book, (folder / "Module.wasm").read_bytes(), meta)
    statement()
    inputs()
    links()
    without = {k: v for k, v in target.items() if k != "nested_calls"}
    callee = next(c for c in target["callees"] if c["function_index"] == index)
    other = lambda **change: {**target, "callees": [{**c, **change} if c is callee else c for c in target["callees"]]}
    changed = lambda name: proof.replace(name, name + "x")
    calls = target["calls"]
    first = calls.index([index, 4])
    fewer = {**target, "calls": calls[:first] + calls[first + 1:]}
    binding = "statement in BendTT"
    audits = [
        (binding, lambda: statement(nest={**plan, "limit": plan["limit"] - 1})),
        (binding, lambda: statement(nest={**plan, "params": plan["params"][1:]})),
        (binding, lambda: statement(nest=None)),
        ("missing loop bound for nested calls", lambda: statement(meta=without)),
        (binding, lambda: statement(changed("Wasm_3a_nested__entry"))),
        (binding, lambda: statement(proof.replace("(Wasm_3a_nested__entry Target_3a_code", f"(Wasm_3a_nested__entry Target_3a_callee{index}"))),
        ("differs from the source traversal", lambda: inputs(without)),
        ("differs from the source traversal", lambda: inputs({**target, "nested_calls": 3})),
        ("differs from the source traversal",
         lambda: inputs(entry={**search, "nest": {**search["nest"], "calls": search["nest"]["calls"][:3]}})),
        ("wrong nested depth limit", lambda: inputs(entry={**search, "nest": {**search["nest"], "limit": 1027}})),
        ("receiver or traversal mismatch", lambda: inputs(entry={**search, "walk": [5, 5]})),
        ("differs from captured declaration", lambda: inputs({**target, "nested": [target["function_index"]]})),
        ("invalid entry to a nested search", lambda: links(meta={**target, "nested_calls": 1})),
        ("invalid nested recursive signature", lambda: links(meta=other(parameters=callee["parameters"][:3] + ["i32"]))),
        ("invalid nested recursive signature", lambda: links(meta=other(results=["i64"]))),
        ("nested back-reference", lambda: links(changed(f"Target_3a_return{index}"))),
        ("missing nested self call in or after the loop", lambda: links(changed(f"Target_3a_backedge{index}"))),
        ("missing nested self call in or after the loop", lambda: links(changed(f"Target_3a_direct{index}"))),
        ("missing nested field-loop self call", lambda: kernel.audit_queries(
            proof, {**without, "parameters": target["parameters"][:2]}, {index: {**callee, "parameters": callee["parameters"][:2]}})),
        ("differs from the BendTT linkage theorem", lambda: links(meta={**target, "nested_calls": 3})),
        ("differs from the BendTT linkage theorem", lambda: links(meta=fewer)),
    ]
    for i, (reason, audit) in enumerate(audits):
        try:
            audit()
        except ValueError as exc:
            assert reason in str(exc), (i, reason, exc)
        else:
            raise AssertionError(f"accepted change {i}: {reason}")
    # Another traversal of the caller would need its own bound.
    for change in ({"nest": {}}, {"fold": {}}, {"output": {}}, {"results": [2]}, {"walk": None},
                   {"walk": [root["slots"][0], 5]}, {"projected": {**root["projected"], "id": -1}}):
        try:
            capture.nested_entry([{**root, **change}, search])
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted a caller with {change}")
    try:
        capture.nested_entry([root, search, search])
    except ValueError:
        pass
    else:
        raise AssertionError("accepted two nested searches")
    print("Rejected", len(audits) + 8, "changed execution statements and bindings")


def source_changes(folder):
    """Change one term of the captured caller at a time. Its source proof has to fail."""
    changes = [
        ("the kind", "G.Constant{0n, 17n}", "G.Constant{0n, 10n}"),
        ("the symbol's sign", "G.Binary{S.SignedLt32{}, G.Member{3n, 11n}", "G.Binary{S.SignedLt32{}, G.Member{3n, 2n}"),
        ("the symbol's row", "G.Index{G.Member{0n, 11n}, G.Widen32{G.Member{3n, 11n}}}", "G.Index{G.Member{0n, 11n}, G.Widen32{G.Member{3n, 2n}}}"),
        ("the type's sign", "G.Binary{S.SignedLt{}, G.Member{4n, 1n}", "G.Binary{S.SignedLt{}, G.Member{4n, 5n}"),
        ("the reference kind", "G.Constant{1n, 7n}", "G.Constant{1n, 8n}"),
        ("the flags", "G.Constant{2n, 4n}", "G.Constant{2n, 8n}"),
        ("the owner", "G.Let{6n, G.Name{2n}", "G.Let{6n, G.Name{1n}"),
        ("the searched symbol", "G.Let{7n, G.Widen32{G.Member{3n, 11n}}", "G.Let{7n, G.Widen32{G.Member{3n, 2n}}"),
        ("the first depth", "G.Let{8n, G.Integer{0n}, body1()", "G.Let{8n, G.Integer{1n}, body1()"),
        ("the nested call limit", "G.Deep{5n, 4n, 130n", "G.Deep{5n, 4n, 129n"),
    ]
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        path = case / "Capture.bend"
        tree = path.read_text()
        for label, before, after in changes:
            assert tree.count(before) == 1, (label, tree.count(before))
            path.write_text(tree.replace(before, after))
            run = subprocess.run(["bend", "Verify.bend"], capture_output=True, text=True, cwd=case, timeout=60)
            where = re.findall(r"--> \S*/(\w+)\.bend", run.stdout + run.stderr)
            assert run.returncode and where and where[0] in ("FreshSource", "NestSource"), (label, where, (run.stdout + run.stderr)[-500:])
    print("Rejected", len(changes), "changes to the captured caller")


def checked_source(ir, root, search):
    """The capture rejects another receiver, a missing argument and a changed search."""
    nodes = ir["nodes"]
    receiver = nodes[nodes[root]["first"]]
    call, = (n for n in nodes.values() if n["kind"] == 20 and root < n["id"] < root + 200)
    owner = nodes[nodes[call["first"]]["next"]]
    symbol = nodes[owner["next"]]
    changes = [(nodes[call["first"]], "symbol", nodes[receiver["next"]]["symbol"]), (call, "type_id", 5),
               (call, "first", owner["id"]), (owner, "next", -1), (symbol, "type_id", 1)]
    for i in search["nest"]["calls"]:
        changes.append((nodes[nodes[i]["first"]], "symbol", receiver["symbol"]))
    reject_ir(ir, root, changes)


def check(folder):
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    record = json.loads((folder / "receipt.json").read_bytes())
    ir, root, source = checked_rows(folder)
    checked_source(ir, root, source.evidence["functions"][1])
    runner(folder, record, source)
    source_changes(folder)
    examples(folder)
    reject_wasm(folder, record, [
        ("name kind", "ac4211520d00", "ac4210520d00"),
        ("symbol sign", "41004e0d01", "41004a0d01"),
        ("type sign", "420053047f", "420057047f"),
        ("reference kind", "4207510b", "4206510b"),
        ("symbol flags", "4206834200", "4202834200"),
        ("early answer", "0d00410021030c010b20002002", "0d00410121030c010b20002002"),
        ("owner", "20002002200541c0", "20002001200541c0"),
        ("searched symbol", "41346a410410fd17410410fd17280200ac4200", "41306a410410fd17410410fd17280200ac4200"),
        ("symbol width", "280200ac420010", "280200ad420010"),
        ("first depth", "ac420010ca07", "ac420110ca07"),
    ], "enter")
