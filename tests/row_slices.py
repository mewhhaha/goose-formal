"""Walks over a slice of records, which no captured record holds."""
import copy
import json
from pathlib import Path
import subprocess

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, contracts, kernel


ROOT = Path(__file__).resolve().parents[1]
NAMES = {"life_field_killed"}
CHANGES = {
    "enter": [("lose the row count", "4220882108", "4221882108")],
    "stop": [("stop at row zero", "4200530d01", "4200570d01"),
             ("admit one row too many", "20085a0440", "2008560440"),
             ("wrong stride", "4105746a", "4104746a"),
             ("miss a match", "2002520d00", "2002510d00"),
             ("leave after one row", "21070c000b0b41", "21070c010b0b41")],
    "step": [("follow the matched field", "41086a410810", "41006a410810")],
}


def refuse(label, call, expected="contract: "):
    try:
        call()
    except ValueError as exc:
        assert expected in str(exc), (label, exc)
    else:
        raise AssertionError(f"accepted {label}")


def source(folder):
    ir, root, _ = checked_rows(folder)
    nodes, types = ir["nodes"], ir["types"]
    fn = nodes[root]
    first = nodes[fn["first"]]
    walk, = (n for n in nodes.values() if n["kind"] == 28)
    borrow = nodes[nodes[walk["right"]]["first"]]
    index = nodes[nodes[borrow["right"]]["left"]]
    step = nodes[nodes[borrow["next"]]["next"]]
    view = types[first["type_id"]]
    record = types[view["element"]]
    link = nodes[nodes[record["first"]]["next"]]
    reject_ir(ir, root, [
        (view, "flags", 0), (view, "array_kind", 6), (view, "storage", 1), (record, "size", 40),
        (link, "integer", 16), (link, "type_id", record["id"]), (index, "type_id", 5), (index, "left", index["right"]),
        (step, "integer", 27), (nodes[step["right"]], "symbol", root),
        (walk, "next", -1), (borrow, "flags", borrow["flags"] | 1),
    ])


def evidence(folder, record):
    """Change the capture and its signature together, so only the archived declarations can differ."""
    _, _, captured = checked_rows(folder)
    proof = (folder / "Proof.bendtt").read_text()
    signature, original = record["signature"], captured.evidence

    def audit(change=None):
        cap = copy.deepcopy(original)
        if change:
            change(cap["functions"][0])
        sig = {**signature, "row_slices": cap["functions"][0].get("row_slices")}
        kernel.audit_inputs(proof, sig, cap, record["function"], record["wasm"])

    def table(change):
        return lambda fn: change(fn["row_slices"][0]["table"])

    audit()
    changes = [
        ("another stride", table(lambda t: t.update(stride=24))),
        ("another offset", table(lambda t: t["columns"][1].update(offset=16))),
        ("another field", table(lambda t: t["columns"][1].update(ordinal=2))),
        ("a narrow link", table(lambda t: t["columns"][1].update(type=4))),
        ("a missing column", table(lambda t: t["columns"].pop())),
        ("another record", table(lambda t: t.update(row=t["row"] + 1))),
        ("another name", lambda fn: fn["row_slices"][0].update(name="const Life[:]")),
        ("a repeated slice", lambda fn: fn["row_slices"].append(fn["row_slices"][0])),
    ]
    for label, change in changes:
        refuse(label, lambda: audit(change), "record slice")
    def callee(fn_columns):
        cap = copy.deepcopy(original)
        fn = copy.deepcopy(cap["functions"][0])
        fn["index"] = 1
        fn["row_slices"][0]["table"]["columns"] = fn_columns
        cap["functions"].append(fn)
        kernel.audit_inputs(proof, signature, cap, record["function"], record["wasm"])

    columns = original["functions"][0]["row_slices"][0]["table"]["columns"]
    callee(columns)
    refuse("swapped columns in a callee", lambda: callee(columns[::-1]), "in a callee")
    refuse("no slice", lambda: audit(lambda fn: fn.pop("row_slices")), "unknown input type")
    refuse("a different signature",
           lambda: kernel.audit_inputs(proof, {**signature, "row_slices": []}, original, record["function"],
                                       record["wasm"]), "slice signature")

    # The same slot supplies the trip limit in each execution theorem.
    rules = kernel.read_contracts(folder / "contracts.json", original)
    slot = capture.walk_parameter(original["functions"][0])
    assert slot == 0

    def statements(book):
        return kernel.exact_checks(book, signature, record["wasm"], rules, None, slot)

    checks = statements(proof)
    for name in ("execution", "compiled", "certified"):
        label = "certified" if name == "certified" else f"Target_3a_{name}"
        marker = f"x4 {kernel.nat(0)})"
        assert checks[name].count(marker) == 1
        before = f"{label} : {checks[name]} ="
        after = before.replace(marker, f"x4 {kernel.nat(1)})")
        assert proof.count(before) == 1
        refuse(name, lambda: statements(proof.replace(before, after)), f"unexpected {label} statement")
    print("Rejected", len(changes) + 3, "slice layouts and three trip limits")


def conditions(folder):
    _, _, captured = checked_rows(folder)
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    path = rules[0]["requires"]
    assert path == ["acyclic", "kills", "next", "first", True]

    def parse(expr, evidence=captured.evidence):
        return contracts.parse_contracts(json.dumps([{**rules[0], "requires": expr}]).encode(), evidence)

    parse(path).audit(proof, kernel.contract_nat, kernel.constructor)
    for i, wrong in [(2, "field"), (3, "field")]:
        changed = parse([*path[:i], wrong, *path[i + 1:]])
        refuse(wrong, lambda: changed.audit(proof, kernel.contract_nat, kernel.constructor), "in BendTT")
    invalid = [[*path[:i], wrong, *path[i + 1:]] for i, wrong in
               [(1, "first"), (1, ["field", "kills", "next"]), (2, "count"), (2, "kills"), (3, True),
                (4, ["==", "field", 1]), (4, False), (4, 1)]]
    invalid += [["earlier", "kills", "next"], ["rows-within", "kills", "next", "kills"],
                ["follow", "kills", "next", "first", True], path[:-1]]
    for expr in invalid:
        refuse(expr, lambda: parse(expr))
    # A 32-bit link is sign extended before the walk tests it.
    narrow = copy.deepcopy(captured.evidence)
    narrow["functions"][0]["row_slices"][0]["table"]["columns"][1]["type"] = 4
    wide, short = (repr(parse(path, e).entry) for e in (captured.evidence, narrow))
    assert "Widen32" not in wide and short.count("Widen32") == 1
    # Another type with the same name must not supply the columns.
    alike = copy.deepcopy(captured.evidence)
    slices = alike["functions"][0]["row_slices"]
    slices.append(copy.deepcopy(slices[0]))
    slices[1]["id"] += 1
    slices[1]["table"]["columns"][1].update(type=4, ordinal=2)
    assert parse(path, alike).entry == parse(path).entry
    print("Rejected two changed and", len(invalid), "ill-typed paths through a slice")


def layouts():
    """Evaluate the source and the model of functions with two slices, on equal rows."""
    goals = {
        "edge_weight": [("[],[],0n", -1), ("[[4n,3n,0n]],[],0n", 0), ("[[4n,3n,0n]],[[9n,1n,77n]],0n", 77),
                        ("[[4n,3n,0n],[5n,3n,1n]],[[9n,1n,77n],[8n,0n,78n]],1n", 78),
                        ("[[4n,3n,0n]],[[9n,1n,77n]],1n", -1)],
        "swapped_parent": [("[],[[4n,3n,0n]],0n", -1), ("[[5n,3n,0n]],[],0n", 5),
                           ("[[5n,3n,0n],[6n,3n,0n]],[[4n,3n,0n]],1n", 6)],
    }
    for name, cases in goals.items():
        run = subprocess.run([ROOT / "gooxedo", "goals", ROOT / "tests/row_slices.goose", name],
                             check=True, capture_output=True, text=True)
        folder = Path(run.stdout.splitlines()[-1])
        values = {n: "S.Good{S.Limit{True{}, 0n}}" if n < 0 else f"S.Good{{S.Word{{{n}n}}}}" for _, n in cases}
        check_examples(folder, [(args, True, values[n]) for args, n in cases], model=True)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    layouts()
    source(folder)
    evidence(folder, record)
    conditions(folder)
    end = "Z.mask(64n)"
    check_examples(folder, [
        (f"[],{end},7n", True, False),
        ("[],0n,7n", False, "S.Fault{}"),
        (f"[[7n,{end}]],0n,7n", True, True),
        (f"[[7n,{end}],[8n,0n]],1n,7n", True, True),
        (f"[[7n,{end}],[8n,0n]],1n,9n", True, False),
        (f"[[7n,1n],[8n,{end}]],0n,8n", True, True),
        (f"[[7n,1n],[8n,{end}]],0n,9n", True, False),
        # A cycle and a missing row fail the entry condition, even where
        # the search would stop before it gets there.
        ("[[7n,0n]],0n,8n", "S.Fault{}", "S.Fault{}"),
        ("[[7n,1n],[8n,0n]],0n,8n", "S.Fault{}", True),
        ("[[7n,1n]],0n,8n", False, "S.Fault{}"),
    ])
    for goal, cases in CHANGES.items():
        reject_wasm(folder, record, cases, goal=goal)


if __name__ == "__main__":
    import sys
    check(Path(sys.argv[1]))
