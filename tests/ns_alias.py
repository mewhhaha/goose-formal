"""Cross-check matching, invalid token ranges and nested loop binding."""
import json
from pathlib import Path
import subprocess

from trusted import contracts, kernel

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


def ranges(folder, captured):
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    views = rules[0]["requires"][2][2][2][1]
    assert views[0] == "valid-views"
    for index, wrong in [(2, "text_start"), (3, "start")]:
        prior, views[index] = views[index], wrong
        request = contracts.parse_contracts(json.dumps(rules).encode(), captured.evidence)
        views[index] = prior
        try:
            request.audit(proof, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert "in BendTT" in str(exc), exc
        else:
            raise AssertionError(f"accepted a changed token range {wrong}")
    for invalid in [
        ["valid-views", ["field", "p", "nodes"], "flags", "next", views[4]],
        ["valid-views", views[1], "start", "end", views[1]],
        ["valid-views", views[1], "start", "unknown", views[4]],
        ["valid-views", views[4], "start", "end", views[4]],
        ["valid-views", views[1], "start", "end"],
    ]:
        rules[0]["requires"] = invalid
        try:
            contracts.parse_contracts(json.dumps(rules).encode(), captured.evidence)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted an invalid range {invalid}")
    print("Rejected two changed and five ill-typed token ranges")


def source(folder):
    ir, root, captured = checked_rows(folder)
    ranges(folder, captured)
    proof = (folder / "Proof.bendtt").read_text()
    original = (folder / "Capture.bend").read_text()
    for before, after in [
        ("G.Each{17n,", "G.Each{18n,"),
        ("G.Member{16n, 2n}", "G.Member{15n, 2n}"),
        ("G.Member{4n, 12n}", "G.Member{4n, 3n}"),
    ]:
        assert original.count(before) == 1, before
        try:
            kernel.audit_tree(proof, original.replace(before, after), captured.evidence["functions"])
        except ValueError as exc:
            assert "differs from BendTT" in str(exc), exc
        else:
            raise AssertionError(f"accepted a changed capture {after}")
    print("Rejected changes to the loop bound, token row and returned scope")
    miss = "S.Good{S.Limit{True{}, 0n}}"
    hit = "S.Good{S.Word{7n}}"
    text = "[5n,6n,5n,6n,7n]"
    tokens = "[[0n,0n,2n],[0n,2n,4n],[0n,3n,5n]]"
    node = "[0n,32n,2n,0n,0n,0n,Z.mask(32n),0n,0n,0n,0n,0n,7n]"
    first = "[0n,32n,2n,2n,0n,0n,1n,0n,0n,0n,0n,0n,9n]"
    bad = "[[0n,4n,3n],[0n,2n,4n]]"
    check_examples(folder, [
        ("[],[],[],0n,False{},0n", True, miss),
        (f"[],{bad},[],Z.mask(64n),True{{}},1n", True, miss),
        ("[],[],[],0n,True{},0n", False, "S.Fault{}"),
        ("[],[],[[]],0n,True{},0n", False, "S.Fault{}"),
        (f"{text},{tokens},[{node}],0n,True{{}},1n", True, hit),
        (f"{text},{tokens},[{node}],0n,True{{}},2n", True, miss),
        (f"{text},{tokens},[{first},{node}],0n,True{{}},1n", True, hit),
        (f"{text},{tokens},[{first},{node}],0n,True{{}},2n", True, "S.Good{S.Word{9n}}"),
        (f"{text},{bad},[{node}],0n,True{{}},1n", False, "S.Fault{}"),
        (f"{text},{bad},[{node}],0n,True{{}},0n", False, hit),
        (f"[],{tokens},[{node}],0n,True{{}},1n", False, "S.Fault{}"),
        (f"{text},{bad},[{node.replace('32n,2n', '0n,2n')}],0n,True{{}},1n", False, miss),
    ])
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    item = nodes[nodes[loop["right"]]["first"]]
    guard = nodes[item["next"]]
    step = nodes[guard["next"]]
    index = nodes[item["right"]]
    scope = nodes[nodes[nodes[guard["right"]]["first"]]["first"]]
    reject_ir(ir, root, [(item, "flags", item["flags"] | 1),
                         (nodes[index["right"]], "symbol", -1),
                         (nodes[step["left"]], "symbol", item["symbol"]),
                         (scope, "symbol", -1)])


def check(folder):
    source(folder)
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    record = json.loads((folder / "receipt.json").read_bytes())
    reject_wasm(folder, record, [
        ("copy width", "41c000fc0a0000", "41c100fc0a0000"),
        ("wrong node kind", "ac4202520d00", "ac4203520d00"),
        ("alias flag", "4220834200510d00", "4221834200510d00"),
        ("compare next as token", "41146a410410fd17", "41206a410410fd17"),
    ], "stop")
    reject_wasm(folder, record, [("scope", "41386a410410fd17", "41146a410410fd17")], "branch0")
    reject_wasm(folder, record, [("next", "41206a410410fd17", "41146a410410fd17")], "next")
    reject_wasm(folder, record, [
        ("admit zero key", "41004c0d002007412010fd17", "4100480d002007412010fd17"),
    ], "read_both", callee="same_name")
    reject_wasm(folder, record, [
        ("byte loop bound", "200c200d5a0d012008", "200c200d560d012008"),
    ], "short", callee="same_name")
    reject_wasm(folder, record, [
        ("nonempty loop bound", "200c200d5a0d012007", "200c200d560d012007"),
    ], "step", callee="same_name")
