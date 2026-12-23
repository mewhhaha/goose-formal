"""Check a search with recursive calls before its table walk as well as inside it."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from nested_calls import answer, condition, runner


def examples(folder):
    """Every kind of answer, each operand, the cutoff and the tables that the condition rejects."""
    end = None

    def node(kind=20, symbol=0, first=end, following=end, left=end, right=end, third=end):
        # Links and names are i32 columns.
        value = lambda n: "Z.mask(32n)" if n is None else f"{n}n"
        row = [0, 0, kind, 0, first, 0, following, left, right, third, 0, symbol]
        return "[" + ",".join(map(value, row)) + "]"

    def case(nodes, value, allowed=True, symbol="7n", depth="0n", start="0n"):
        return f"[{','.join(nodes)}],{start},{symbol},{depth}", allowed, answer(value)

    name, leaf = node(17, 7), node(12)
    near = dict(depth="22n")
    sys.setrecursionlimit(20000)  # the expanded recursion is one nested term
    check_examples(folder, [
        case([name], True),
        case([name], False, symbol="8n"),
        *[case([node(kind, 7, left=1), name], False, **near) for kind in (12, 13, 14, 15, 16, 47)],
        case([node(17, 1, left=1), name], False, **near),  # a name has no children
        *[case([node(**{link: 1}), name], True, **near) for link in ("first", "left", "right", "third")],
        *[case([node(**{link: 1}), leaf], False, **near) for link in ("first", "left", "right", "third")],
        case([node(following=1), name], False, **near),
        case([node(first=1), node(12, following=2), name], True, **near),
        case([node(first=1, left=2, right=2, third=2), leaf, leaf], False, **near),
        # The depth of the last call that still reads its row, and the next one.
        case([node(left=1), node(right=2), leaf], False, **near),
        case([node(left=1), node(right=2), node(third=3), leaf], True, **near),
        case([node(left=0)], True, **near),
        case([], True, start="Z.mask(64n)", **near),
        case([leaf], False, depth="24n"),
        case([leaf], True, depth="25n"),
        case([leaf], True, depth="Z.weight(62n)"),
        case([node(17, end)], True, symbol="Z.mask(64n)", **near),
        case([node(17, end)], False, symbol="Z.mask(32n)", **near),
        # The condition covers every row, even if the search stops first.
        case([leaf], False, False, depth="Z.mask(64n)"),
        case([], None, False, **near),
        case([node(left=1, right=5), name], True, False, **near),
        case([node(left=1, right=5), leaf], None, False, **near),
        case([node(right=5)], True, False, depth="24n"),  # answered past the cutoff
        case([node(first=1), node(12, following=1)], None, False, **near),  # sibling cycle
        case([node(first=1), node(following=1, left=2), name], True, False, **near),
    ], evaluate=True)


def source_changes(folder):
    """Change one term of the captured tree at a time. The source proof has to fail."""
    call = lambda link: f"G.Let{{1n, G.Widen32{{G.Member{{4n, {link}n}}}}, G.Let{{2n, G.Name{{2n}}, G.Let{{3n, "
    deeper = "G.Compute{S.Plus{}, False{}, G.Name{3n}, G.Integer{1n}}"
    test = lambda link: f"G.Binary{{S.SignedGe32{{}}, G.Member{{4n, {link}n}}, G.Integer{{0n}}}}"
    child = "G.Let{1n, G.Widen32{G.Name{6n}}"
    changes = [
        *[("an operand", call(link), call(other)) for link, other in ((7, 8), (8, 9), (9, 7))],
        *[("an operand test", test(link), test(other)) for link, other in ((7, 8), (8, 9), (9, 7))],
        ("an operand depth", call(8) + deeper, call(8) + "G.Name{3n}"),
        ("the child", child, "G.Let{1n, G.Name{1n}"),
        ("the child depth", child + ", G.Let{2n, G.Name{2n}, G.Let{3n, " + deeper,
         child + ", G.Let{2n, G.Name{2n}, G.Let{3n, G.Name{3n}"),
        ("the first child", "G.Let{6n, G.Member{4n, 4n}", "G.Let{6n, G.Member{4n, 6n}"),
        ("the next sibling", "G.Pair{G.Widen32{G.Name{6n}}, G.Integer{6n}}", "G.Pair{G.Widen32{G.Name{6n}}, G.Integer{7n}}"),
        ("the name", "G.Constant{0n, 17n}", "G.Constant{0n, 18n}"),
        ("the symbol", "G.Widen32{G.Member{4n, 11n}}", "G.Widen32{G.Member{4n, 9n}}"),
        ("a literal kind", "G.Constant{6n, 47n}", "G.Constant{6n, 46n}"),
        ("the cutoff", "G.Integer{24n}", "G.Integer{23n}"),
        ("the nested call limit", "G.Deep{0n, 4n, 26n", "G.Deep{0n, 4n, 25n"),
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
            assert run.returncode and where and where[0] in ("HeapSource", "HeapAnswer"), (label, (run.stdout + run.stderr)[-500:])
    print("Rejected", len(changes), "changes to the captured recursion")


def checked_source(ir, root, nested):
    """The capture rejects calls that leave the shape of the recursion."""
    nodes = ir["nodes"]
    function = nodes[root]
    owner = nodes[function["first"]]
    calls = [nodes[i] for i in nested]
    assert len(calls) == 4
    guard = nodes[nodes[function["right"]]["first"]]
    loop, = (n for n in nodes.values() if n["kind"] == 28 and root < n["id"] < max(nested) + 50)
    found = nodes[nodes[loop["right"]]["first"]]
    advance = nodes[found["next"]]
    changes = [(guard, "third", guard["right"]), (guard, "kind", 28), (loop, "third", guard["right"]),
               (found, "type_id", 1), (advance, "integer", 27),
               (nodes[advance["left"]], "symbol", owner["symbol"]), (advance, "kind", 27)]
    for call in calls:
        receiver = nodes[call["first"]]
        changes += [(receiver, "symbol", nodes[owner["next"]]["symbol"]), (call, "type_id", 5),
                    (nodes[receiver["next"]], "next", -1), (call, "first", receiver["next"])]
    reject_ir(ir, root, changes)


def check(folder):
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    record = json.loads((folder / "receipt.json").read_bytes())
    ir, root, source = checked_rows(folder)
    checked_source(ir, root, source.evidence["functions"][0]["nest"]["calls"])
    condition(folder)
    runner(folder, record, source)
    source_changes(folder)
    examples(folder)
    # A row pointer plus a column, and the rest of one operand.
    column = lambda offset: f"1741{offset}6a410410fd17410410fd17280200"
    argument = "ac2002200342017c10ff1145"
    test = "4100480d00"
    reject_wasm(folder, record, [
        ("cutoff", "20034218570d01", "20034217570d01"),
        ("answer past the cutoff", "410121040c010b200041f602", "410021040c010b200041f602"),
        ("name kind", "4211520d00", "4212520d00"),
        ("symbol", column("34"), column("30")),
        ("first literal", "ac420c51", "ac420b51"),
        ("last literal", "ac422f520d01", "ac422e520d01"),
        ("literal answer", "0b410021040c010b", "0b410121040c010b"),
    ], "enter")
    for goal, offset, other in (("left", "24", "28"), ("right", "28", "2c"), ("third", "2c", "24")):
        reject_wasm(folder, record, [
            ("operand test", column(offset) + test, column(other) + test),
            ("operand", column(offset) + argument, column(other) + argument),
            ("operand depth", column(offset) + argument, column(offset) + argument.replace("4201", "4202")),
        ], goal + "_test")
    reject_wasm(folder, record, [
        ("operand answer", "410121040c010b0240200641c00010fd1741286a", "410021040c010b0240200641c00010fd1741286a"),
    ], "left_told")
    reject_wasm(folder, record, [("first child", column("18") + "2106", column("20") + "2106")], "begins")
    reject_wasm(folder, record, [
        ("child row", "20002006" + argument, "20002006" + argument.replace("ac", "ad", 1)),
        ("child symbol", "20002006" + argument, "20002006" + argument.replace("2002", "2003", 1)),
        ("child depth", "20002006" + argument, "20002006" + argument.replace("4201", "4200")),
    ], "visit")
    reject_wasm(folder, record, [("next sibling", column("20") + "2106", column("24") + "2106")], "move")
    reject_wasm(folder, record, [("child answer", "410121040c030b", "410021040c030b")], "answered")
    reject_wasm(folder, record, [("last answer", "410021040c000b2005", "410121040c000b2005")], "stop")
