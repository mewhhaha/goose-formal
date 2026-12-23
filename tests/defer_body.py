"""Check a nested walk whose outer loop has a continue and copies each entry it reads."""
import json
from pathlib import Path
import subprocess
import sys

from trusted import contracts, kernel

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from nested_scans import answer, audit, source_changes


def examples(folder):
    """Entries that are skipped, that match at each depth, and tables that the condition rejects."""
    end = -1
    cell = lambda n, bits=64: f"Z.mask({bits}n)" if n == end else f"{n}n"
    table = lambda rows: "[" + ",".join("[" + ",".join(row) + "]" for row in rows) + "]"
    node = lambda kind, symbol=end: ["0n", "0n", f"{kind}n", *["0n"] * 8, cell(symbol, 32)]
    entry = lambda at, owner: [cell(at), "0n", cell(owner)]
    # Function 3 is inside function 2, which is inside function 1. Nodes 0
    # and 4 are defers and node 5 is another loop.
    nodes = [node(59), *[node(43, n) for n in (0, 1, 2)], node(59), node(28)]
    owners = [end, 1, 2]

    def case(value, stack, start, allowed=True, count=None, nodes=nodes, owners=owners):
        symbols = [["0n"] * 7 + [cell(n)] for n in owners]
        count = len(stack) if count is None else count
        return (f"{table(nodes)},{table(symbols)},{table([entry(*e) for e in stack])},{cell(start)},{count if isinstance(count, str) else cell(count)}",
                allowed, answer(value))

    sys.setrecursionlimit(20000)
    check_examples(folder, [
        case(False, [], 1),
        *[case(owner <= start, [(0, owner)], start) for owner in (1, 2, 3) for start in (1, 2, 3)],
        case(False, [(5, 3)], 3),  # another loop is skipped
        case(True, [(4, 1), (5, 3), (5, 3)], 3),
        case(True, [(0, 3), (4, 2)], 2),
        case(False, [(0, 1)], end),
        case(True, [(0, 1)], 1, nodes=[node(59), node(28)]),  # the match comes before the kind
        case(False, [(0, 9)], 1, nodes=[node(59), node(43)]),  # a function without a name
        case(False, [(0, 1)], 3, count=0),  # an entry above the count
        # The condition asks for every entry and every owner, needed or not.
        case(True, [(9, 0), (0, 2)], 2, False),
        case(None, [(0, 2), (9, 0)], 2, False),
        case(None, [(0, 2)], 2, False, count=2),
        case(True, [(0, 3)], 3, False, owners=[end, 1]),
        case(None, [(0, 1)], 3, False, owners=[end, 1]),
        case(True, [(0, 9)], 9, False),
        # The owners form a cycle, so the condition has no answer either.
        case(None, [(0, 9)], 3, "S.Fault{}", owners=[3, 1, 2]),
        case(False, [(5, 9)], 3, "S.Fault{}", owners=[3, 1, 2]),
        case(None, [], 1, "S.Fault{}", count="1n+Z.mask(63n)"),  # the count has no predecessor
    ], evaluate=True)


def conditions(folder):
    """A walk may start at an expression. Its key is a new name, local to the walk."""
    _, _, captured = checked_rows(folder)
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    entries, owners = rules[0]["requires"][1:]
    assert entries[0] == owners[0] == "along" and len(entries) == len(owners) == 7
    parse = lambda: contracts.parse_contracts(json.dumps(rules).encode(), captured.evidence)
    parse().audit(proof, kernel.contract_nat, kernel.constructor)
    field = lambda record, name: ["field", record, name]
    changed = [
        (entries, 2, field("p", "nodes"), "another table for the bound"),
        (entries, 3, ["signed>=", "at", 1], "a walk that leaves out the first entry"),
        (entries, 4, entries[4][1], "an entry without a valid node"),
        (entries, 5, ["i64.sub", "at", 2], "every other entry"),
        (entries, 6, field("c", "loop_count"), "a walk from the entry above"),
        (owners, 4, owners[4][1], "a function without a valid symbol"),
        (owners, 6, field("c", "loop_count"), "a walk from another function"),
    ]
    for walk, k, wrong, label in changed:
        old, walk[k] = walk[k], wrong
        try:
            parse().audit(proof, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert "definition in BendTT" in str(exc), (label, exc)
        else:
            raise AssertionError(f"accepted {label}")
        walk[k] = old
    refused = [(1, "p", "new name"), (1, "c.count", "new name"), (1, "0", "new name"), (1, "true", "new name"),
               (1, 3, "i64 key parameter"), (6, "at", "unknown parameter 'at'"), (6, 0, "i64 start"), (6, ["==", 1, 1], "i64 start"),
               (6, ["cell", field("p", "nodes"), ["i64.sub", field("c", "loop_count"), 1], "kind"], "i64 start")]
    for k, wrong, reason in refused:
        old, entries[k] = entries[k], wrong
        try:
            parse()
        except ValueError as exc:
            assert reason in str(exc), (wrong, exc)
        else:
            raise AssertionError(f"accepted {wrong} as operand {k}")
        entries[k] = old
    # The key means nothing outside its own walk. A walk inside another one
    # needs a second name.
    inner = ["along", "at", *owners[2:]]
    for walk, k, wrong, reason in [(owners, 6, "at", "unknown parameter 'at'"),
                                   (entries, 4, ["&&", entries[4], inner], "new name")]:
        old, walk[k] = walk[k], wrong
        try:
            parse()
        except ValueError as exc:
            assert reason in str(exc), (reason, exc)
        else:
            raise AssertionError(f"accepted {reason}")
        walk[k] = old
    old, entries[4] = entries[4], ["&&", entries[4], owners]
    parse()
    entries[4] = old
    print("Rejected", len(changed) + len(refused) + 2, "changed walk conditions")


def checked_source(ir, root):
    nodes = ir["nodes"]
    inside = [n for n in nodes.values() if root < n["id"] < root + 100]
    outer, inner = sorted((n for n in inside if n["kind"] == 28), key=lambda n: n["next"] < 0)
    first = next(n for n in inside if n["next"] == outer["id"])
    start = next(n for n in inside if n["next"] == inner["id"])
    entry = nodes[nodes[outer["right"]]["first"]]
    step = nodes[entry["next"]]
    again, = (n for n in inside if n["kind"] == 35)
    stop, = (n for n in inside if n["kind"] == 34)
    advance = next(n for n in inside if n["kind"] == 36 and n is not step)
    reject_ir(ir, root, [
        (first, "flags", 0), (start, "flags", 0), (start, "type_id", 4), (entry, "flags", 1),
        (step, "integer", 18), (nodes[step["left"]], "symbol", start["symbol"]),
        # A jump out of the wrong loop, or of the other kind.
        (again, "symbol", inner["id"]), (again, "kind", 34), (stop, "symbol", outer["id"]), (stop, "kind", 35),
        (nodes[advance["left"]], "symbol", first["symbol"]), (inner, "third", again["id"]), (outer, "next", -1),
    ])


SOURCE = [
    ("the first entry", "G.Member{1n, 106n}, G.Integer{1n}", "G.Member{1n, 106n}, G.Integer{2n}"),
    ("the next entry", "False{}, G.Name{2n}, G.Integer{1n}", "False{}, G.Name{2n}, G.Integer{2n}"),
    ("the kind of a defer", "G.Constant{0n, 59n}", "G.Constant{0n, 58n}"),
    ("the start of the inner walk", "G.Let{4n, G.Member{1n, 70n}", "G.Let{4n, G.Member{1n, 106n}"),
    ("the function of an entry", "G.Binary{S.Eq{}, G.Member{3n, 2n}, G.Name{4n}}", "G.Binary{S.Eq{}, G.Member{3n, 0n}, G.Name{4n}}"),
    ("the kind of a function", "G.Constant{1n, 43n}", "G.Constant{1n, 42n}"),
    ("the end of the inner walk", "G.Binary{S.Or{}", "G.Binary{S.And{}"),
    ("the owner", "G.Integer{11n}}}}, G.Integer{7n}}", "G.Integer{11n}}}}, G.Integer{8n}}"),
    ("the found answer", "G.Block{G.Return{G.Boolean{True{}}}}", "G.Block{G.Return{G.Boolean{False{}}}}"),
    ("the last answer", "G.Return{G.Boolean{False{}}}}}}}", "G.Return{G.Boolean{True{}}}}}}}"),
]
# Both loops have a theorem `visit`. A change reaches only one of them.
WASM = {
    "entered": [("first entry", "29030042017d2109", "29030042027d2109")],
    "visit": [
        ("next entry", "200942017d2109", "200942027d2109"),
        ("kind of a defer", "423b52450d00", "423a52450d00"),
        ("skip of an entry", "240b0c010b2001", "240b0c000b2001"),
        ("start of the inner walk", "41900b6a4108", "41e00d6a4108"),
        ("function of the copied entry", "41106a4108", "41006a4108"),
        ("kind of a function", "422b52047f", "422a52047f"),
        ("sign of a symbol", "4100480b450d00", "41004c0b450d00"),
        ("end of the inner walk", "240b0c020b2000", "240b0c010b2000"),
        ("owner of a function", "41386a4108", "41306a4108"),
        ("found answer", "410121020c050b", "410021020c050b"),
    ],
    "shown": [("last answer", "0b0b410021020c000b", "0b0b410121020c000b")],
}


def check(folder):
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    record = json.loads((folder / "receipt.json").read_bytes())
    ir, root, source = checked_rows(folder)
    audit(folder, record, source)
    checked_source(ir, root)
    conditions(folder)
    examples(folder)
    source_changes(folder, SOURCE, ("DeferSource", "DeferModel"))
    for goal, cases in WASM.items():
        reject_wasm(folder, record, cases, goal)
