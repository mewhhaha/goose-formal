"""Check a table walk inside another one, and a search over integers that both can call."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from trusted import capture, contracts, kernel

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


ROOT = Path(__file__).resolve().parents[1]


def table(rows, bits=64):
    """Quote rows. A negative number becomes its bit pattern."""
    cell = lambda n: f"Z.mask({bits}n)" if n == -1 else f"{n}n"
    return "[" + ",".join("[" + ",".join(map(cell, row)) + "]" for row in rows) + "]"


def answer(value):
    if value is None:
        return "S.Fault{}"
    if isinstance(value, bool):
        return f"S.bit({value}{{}})"
    return "S.Good{S.Limit{True{},0n}}" if value == -1 else f"S.word({value}n)"


def fixture(goosew):
    """Compare the captured trees with the extracted models on small loops of each kind."""
    source = Path(__file__).with_suffix(".goose")
    end = -1
    link = lambda n: "Z.mask(64n)" if n == end else f"{n}n"

    # Rows are kind, first, next and other.
    def ahead(nodes, value, goal=7, start=0):
        return f"{table(nodes)},{link(start)},{goal}n", True, answer(value)

    def crosses(nodes, links, value, goal=7, start=0):
        return f"{table(nodes)},{table(links)},{link(start)},{goal}n", True, answer(value)

    def counts(values, low, high, goal, value):
        nodes = [[0, end, n, end] for n in values]
        return f"{table(nodes)},{low}n,{high}n,{link(goal)}", True, answer(value)

    grid = [[0, 0, 1, end], [3, 1, 2, end], [4, 3, end, end]]
    cases = {
        "ahead": [
            ahead([[0, end, 1, 1]], True),  # equal to the cursor after it moved
            ahead([[0, end, 1, 0], [0, end, end, 0]], False),  # equal to the cursor before it moved
            ahead([[7, end, 1, 1], [0, end, end, 5]], False),
            ahead([[7, end, 1, 1], [0, end, end, end]], True),
            ahead([[0, end, 1, 0]], None),
            ahead([], None),
            ahead([], False, start=end),
            ahead([[0, end, 0, 5]], None),  # a self link
        ],
        "crosses": [
            crosses(grid, [[3, end, end, 7], [5, end, 2, 7], [3, end, end, 7], [4, end, end, 7]], True),
            crosses(grid, [[3, end, end, 7], [5, end, 2, 7], [3, end, end, 6], [4, end, end, 7]], True),
            crosses(grid, [[3, end, end, 7], [5, end, 2, 7], [3, end, end, 6], [3, end, end, 7]], False),
            crosses(grid, [[3, end, end, 7], [5, end, 2, 7]], None),
            crosses(grid[:1], [], None),
            crosses(grid, [[0, end, end, 0], [5, end, 1, 7]], None),  # an inner cycle
            crosses([[0, 9, end, end]], [], False),  # the inner walk never starts
            crosses([[1, end, end, end]], [], False),
            # Each entry has the whole inner bound, here twice both rows.
            crosses([[1, 0, 1, end], [2, 0, end, end]], [[1, end, 1, 6], [2, end, end, 7]], True),
        ],
        "counts": [
            counts([5, end, end], 0, 3, end, 1),
            counts([5, 6], 0, 2, end, end),
            counts([5, 6], 1, 1, end, end),
            counts([5, 6], 1, 0, end, end),
            counts([5, 6], 0, 3, end, None),
            *[counts([1, 3, 5, 7, 9], 0, 5, n, n // 2 if n % 2 else end) for n in range(11)],
            counts([1, 3, 5, 7, 9], 3, 5, 1, end),
            counts([1, 3], 0, 9, 9, None),
        ],
    }
    for name, rows in cases.items():
        out = subprocess.check_output([ROOT / "gooxedo", "goals", "--library", source, name],
                                      text=True, stderr=subprocess.DEVNULL)
        check_examples(Path(out.splitlines()[-1]), rows, model=True, evaluate=True, predicate=name != "counts")
    ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source]))
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    refused = {
        "deeper": ("loop nested too deeply", "expected one return in a nested walk"),
        "two_answers": ("expected one return in a nested walk", "expected one return in a nested walk"),
        "shared_cursor": ("expected an update of the current cursor", "unexpected loop update"),
        "three_locals": ("invalid counter or shifted word", "expected two integer locals"),
    }
    for name, (reason, message) in refused.items():
        try:
            capture.capture_root(ir, roots[name])
        except ValueError as exc:
            assert reason in str(exc), (name, exc)
        else:
            raise AssertionError(f"captured {name}")
        model = subprocess.run([ROOT / "gooxedo", "model", "--library", source, name], capture_output=True, text=True)
        assert model.returncode and message in model.stderr, model
    print("Refused", len(refused), "other nested loops")


def find_examples(folder):
    """Both sides of the switch to halving, runs inside a longer table and every rejected run."""
    keys = [1, 3, 4, 6, 7, 9, 12, 13, 15, 20, 21, 22]

    def case(first, count, root, value, allowed=True, rows=keys, at=0):
        args = f"{table([[first, count]], 32)},{table([[n] for n in rows], 32)}"
        return f"{args},{at}n,{'Z.mask(64n)' if root == -1 else f'{root}n'}", allowed, answer(value)

    def expected(first, count, root):
        run = keys[first:first + count]
        return first + run.index(root) if root in run else -1

    sys.setrecursionlimit(20000)
    check_examples(folder, [
        *[case(first, count, root, expected(first, count, root))
          for first, count in ((0, 12), (1, 8), (1, 7), (5, 0), (11, 1)) for root in (1, 3, 9, 12, 22, 5)],
        case(0, 12, -1, -1),
        case(3, 9, 0, -1),
        case(0, 8, 23, -1),
        case(-1, 0, 3, -1),  # an empty run can start anywhere
        case(0, 1, -1, 0, rows=[-1]),
        case(0, 2, 7, 0, rows=[7, 7]),
        # Runs that leave the table, even if the search stops before its end.
        case(9, 5, 20, 9, False),
        case(9, 5, 2, None, False),
        case(5, 10, 25, None, False),
        case(-1, 9, 3, 1, False),
        case(-1, 9, 0, None, False),
        case(0, -1, 3, -1, False),
        case(0, 1, 1, None, False, at=1),
    ], evaluate=True)


def effect_examples(folder):
    """Walks with a hit in any row, in no row, and tables that the condition rejects."""
    end = -1
    alternative = lambda root, following: [root, 0, 0, 0, following]
    cell = lambda refs, following: [0, 0, 0, 0, refs, *[0] * 13, following]
    frame = lambda first: [*[0] * 16, first]
    # Set 0 is the chain 0, 1, 2 of alternatives with roots 1, 2 and 3.
    # The cells of the frame refer to sets 1, 2 and 1.
    alternatives = [alternative(n, k) for n, k in ((1, 1), (2, 2), (3, end), (2, 4), (5, 5), (3, end))]
    roots = [[0, n] for n in (0, 0, 1, 0)]
    sets = [[0, 3], [3, 1], [4, 2], [end, 0]]
    cells = [cell(1, 1), cell(2, end), cell(3, 2)]

    def case(value, allowed=True, place=0, name=0, frames=(0, 0), **tables):
        rows = {"roots": roots, "sets": sets, "alternatives": alternatives, "cells": cells, **tables}
        args = [table(rows[k], 32) for k in rows] + [table([frame(n) for n in frames])]
        return f"{','.join(args)},{place}n,{name}n", allowed, answer(value)

    sys.setrecursionlimit(20000)
    check_examples(folder, [
        case(True),  # root 3 is in the set of the second cell
        case(False, frames=(0, 0), cells=[cell(3, end)]),
        case(True, frames=(2, 0), cells=[cell(3, 1), cell(3, 2), cell(2, end)]),  # only in the last cell
        case(False, frames=(end, end)),
        case(False, place=3),  # an empty first set
        case(True, name=1),  # only root 2 belongs to frame 1
        case(False, name=1, frames=(0, 1)),
        # The answer needs the root of the same alternative as the frame.
        case(False, roots=[[0, 0], [0, 5], [0, 5], [0, 5]]),
        case(False, alternatives=[alternative(0, end), *alternatives[1:]], sets=[[0, 1], [0, 1]], cells=[cell(1, end)]),
        # An unused run of alternatives still has to be valid.
        case(True, False, sets=[*sets, [5, 2]]),
        case(None, False, frames=(5, 0)),
        case(None, False, frames=()),
        case(None, False, place=9),
        case(False, False, name=5),
        case(None, False, roots=[[0, 9]]),
        case(None, False, alternatives=[alternative(1, 1), alternative(2, 0)], sets=[[0, 0]] * 4),  # a cycle
        case(None, False, cells=[cell(3, 1), cell(3, 0)]),
    ], evaluate=True)


def audit(folder, record, source):
    """The execution statement fixes both loop budgets and lists each callee over integers."""
    proof = (folder / "Proof.bendtt").read_text()
    functions = source.evidence["functions"]
    root, target = functions[0], record["wasm"]
    rules = kernel.read_contracts(folder / "contracts.json", source.evidence)
    budgets = capture.loop_budgets(functions)
    walk, search = capture.walk_parameter(root), capture.search_parameter(root)

    def statement(book=proof, meta=target, visits=budgets):
        kernel.exact_checks(book, record["signature"], meta, rules, None, walk, search, budgets=visits)

    signature = {**root, "parameters": source.parameters, "memory": source.memory}

    def inputs(meta=target, change=lambda i, f: f):
        evidence = {**source.evidence, "functions": [change(i, f) for i, f in enumerate(functions)]}
        kernel.audit_inputs(proof, signature, evidence, root["function"], meta)

    statement()
    inputs()
    outer, inner = budgets
    binding = "statement in BendTT"
    integers = "loops over integers differ from the source"
    limit = lambda n: lambda i, f: {**f, "rounds": n} if "rounds" in f else f
    longer = lambda: inputs(change=limit(64))
    wrong = [
        (binding, lambda: statement(visits=None)),
        (binding, lambda: statement(visits=(outer, "1n"))),
        (binding, lambda: statement(visits=("64n", inner))),
        (binding, lambda: statement(proof.replace("Wasm_3a_nested__loops", "Wasm_3a_run"))),
        (integers, longer),
        (integers, lambda: inputs({**target, "rounds": [target["function_index"]]})),
    ]
    if not any("rounds" in f for f in functions):
        wrong = [w for w in wrong if w[1] is not longer]
    if "rounds" in target:
        wrong += [
            (binding, lambda: statement(visits=(inner, outer))),
            (binding, lambda: statement(meta={**target, "rounds": []})),
            (integers, lambda: inputs({k: v for k, v in target.items() if k != "rounds"})),
            (integers, lambda: inputs({**target, "rounds": target["rounds"] * 2})),
        ]
    for i, (reason, check_) in enumerate(wrong):
        try:
            check_()
        except ValueError as exc:
            assert reason in str(exc), (i, exc)
        else:
            raise AssertionError(f"accepted change {i}")
    # Any other traversal would need a budget of its own.
    changed = [{"fold": {}}, {"walks": [[0, 1], [0, 2]]}, {"revision": 1}, {"writer": {}}, {"projected": None},
               {"rounds": 65, "walk": [0, 1]}]
    only = {k: v for k, v in root.items() if k not in ("walk", "inner_walk", "rounds")}
    capture.loop_budgets([only, {**only, "rounds": 65}])
    callees = [{"walk": [0, 1]}, {"fold": {}}, {"revision": 1}, {"nest": {}}]
    for rows in ([[{**root, **c}, *functions[1:]] for c in changed] + [[only, {**only, "rounds": 65, **c}] for c in callees]):
        try:
            capture.loop_budgets(rows)
        except ValueError:
            pass
        else:
            raise AssertionError("accepted a loop without a budget")
    print("Rejected", len(wrong) + len(changed) + len(callees), "changed loop budgets")


def runs(folder):
    """The proof names the audited columns, and each must be a signed i32 of the row."""
    _, _, captured = checked_rows(folder)
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    path = rules[0]["requires"][2][2][2]
    assert path[0] == "valid-runs"
    parse = lambda: contracts.parse_contracts(json.dumps(rules).encode(), captured.evidence)
    parse().audit(proof, kernel.contract_nat, kernel.constructor)
    accepted = [(4, ["field", "l", "cells"])]
    refused = [(1, ["param", "l"]), (1, ["param", "frame"]), (2, "count"), (2, "absent"), (3, "first"), (3, 1),
               (4, ["param", "frame"]), (4, ["cell", ["field", "l", "sets"], "places", "first"])]
    for index, value in accepted + refused:
        previous, path[index] = path[index], value
        try:
            request = parse()
        except ValueError:
            assert (index, value) in refused, (index, value)
        else:
            assert (index, value) in accepted, (index, value)
            try:
                request.audit(proof, kernel.contract_nat, kernel.constructor)
            except ValueError as exc:
                assert "in BendTT" in str(exc), exc
            else:
                raise AssertionError("accepted a proof of another condition")
        path[index] = previous
    print("Rejected", len(accepted + refused), "changed run conditions")


def source_changes(folder, changes, files):
    """Change one term of the captured tree at a time. The source proof has to fail."""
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
            assert run.returncode and where and where[0] in files, (label, where, (run.stdout + run.stderr)[-500:])
    print("Rejected", len(changes), "changes to the captured loops")


FIND_SOURCE = [
    ("the empty run", "G.Binary{S.Eq{}, G.Name{4n}, G.Integer{0n}}", "G.Binary{S.Eq{}, G.Name{3n}, G.Integer{0n}}"),
    ("the switch to halving", "G.Integer{8n}", "G.Integer{9n}"),
    ("the start of the range", "G.Let{5n, G.Integer{0n}", "G.Let{5n, G.Integer{1n}"),
    ("the midpoint", "G.SignedShr{G.Compute{S.Minus{}, False{}, G.Name{8n}, G.Name{7n}}, G.Integer{1n}}",
     "G.SignedShr{G.Compute{S.Minus{}, False{}, G.Name{8n}, G.Name{7n}}, G.Integer{2n}}"),
    ("the lower end", "G.Let{7n, G.Compute{S.Plus{}, False{}, G.Name{9n}, G.Integer{1n}}", "G.Let{7n, G.Compute{S.Plus{}, False{}, G.Name{9n}, G.Integer{2n}}"),
    ("the upper end", "G.Let{8n, G.Name{9n}, G.Recur{}}", "G.Let{8n, G.Name{7n}, G.Recur{}}"),
    ("the order of the halves", "G.Binary{S.SignedLt{}, G.Name{10n}, G.Name{2n}}", "G.Binary{S.SignedLt{}, G.Name{2n}, G.Name{10n}}"),
    ("the answer", "G.Return{G.Name{9n}}", "G.Return{G.Name{7n}}"),
]
EFFECT_SOURCE = [
    ("the absent root", "G.Binary{S.Ne{}, G.Name{4n}, G.Integer{0n}}", "G.Binary{S.Ne{}, G.Name{4n}, G.Integer{1n}}"),
    ("the frame of the root", "G.Pair{G.Widen32{G.Name{4n}}, G.Integer{1n}}", "G.Pair{G.Widen32{G.Name{3n}}, G.Integer{1n}}"),
    ("the start of the inner walk", "G.Pair{G.Name{2n}, G.Integer{16n}}", "G.Pair{G.Name{1n}, G.Integer{16n}}"),
    # The set belongs to the cell of this visit, and the root to the
    # alternative of the enclosing one.
    ("the searched set", "G.Let{8n, G.Widen32{G.Member{6n, 4n}}", "G.Let{8n, G.Widen32{G.Member{6n, 18n}}"),
    ("the searched root", "G.Let{9n, G.Widen32{G.Name{4n}}", "G.Let{9n, G.Widen32{G.Name{3n}}"),
    ("the inner cursor", "G.Let{5n, G.Widen32{G.Member{6n, 18n}}", "G.Let{5n, G.Name{5n}"),
    ("the found answer", "G.Block{G.Return{G.Boolean{True{}}}}", "G.Block{G.Return{G.Boolean{False{}}}}"),
    ("the last answer", "G.Return{G.Boolean{False{}}}}}}}", "G.Return{G.Boolean{True{}}}}}}}"),
]


def checked_find(ir, root):
    nodes = ir["nodes"]
    inside = [n for n in nodes.values() if root < n["id"] < root + 200]
    ranged, = (n for n in inside if n["kind"] == 29)
    loop, = (n for n in inside if n["kind"] == 28)
    low = next(n for n in inside if n["kind"] == 10 and n["next"] >= 0 and nodes[n["next"]]["next"] == loop["id"])
    high = nodes[low["next"]]
    span = nodes[ranged["left"]]
    mid = nodes[nodes[loop["right"]]["first"]]
    owner = nodes[nodes[root]["first"]]
    reject_ir(ir, root, [
        (low, "flags", 0), (high, "flags", 0), (high, "type_id", 4), (loop, "third", nodes[loop["right"]]["first"]),
        (loop, "left", low["right"]), (span, "integer", 18), (span, "third", span["left"]), (span, "type_id", 4),
        (ranged, "next", -1), (mid, "flags", 1), (nodes[loop["next"]], "next", ranged["id"]), (owner, "type_id", 5),
    ])


def checked_effect(ir, root):
    nodes = ir["nodes"]
    inside = [n for n in nodes.values() if root < n["id"] < root + 200]
    outer, inner = sorted((n for n in inside if n["kind"] == 28), key=lambda n: n["next"] < 0)
    start = next(n for n in inside if n["kind"] == 10 and n["next"] == inner["id"])
    cell = nodes[nodes[inner["right"]]["first"]]
    guard = nodes[cell["next"]]
    advance = nodes[guard["next"]]
    found = nodes[nodes[guard["right"]]["first"]]
    at = nodes[nodes[outer["right"]]["first"]]
    reject_ir(ir, root, [
        (start, "flags", 0), (start, "type_id", 1), (inner, "third", guard["right"]), (guard, "third", guard["right"]),
        (found, "next", advance["id"]), (advance, "integer", 27), (advance, "next", found["id"]),
        (nodes[advance["left"]], "symbol", at["symbol"]), (nodes[nodes[cell["right"]]["left"]], "kind", 20),
    ])


FIND_WASM = {
    "entered": [
        ("empty run", "20054200520d00427f", "20054200510d00427f"),
        ("switch to halving", "2005420859", "2005420959"),
        ("count column", "41046a410410fd17410410fd17280200ac2105", "41006a410410fd17410410fd17280200ac2105"),
        ("start of the range", "42002106200521070240", "42012106200521070240"),
    ],
    "visit": [
        ("key in the range", "200251450d00200420", "200252450d00200420"),
        ("answer in the range", "200420087c21030c05", "200420087d21030c05"),
        ("step of the range", "200642017c21060c000b", "200642027c21060c000b"),
    ],
    "cut": [
        ("midpoint", "7d4201877c2105", "7d4202877c2105"),
        ("answer at the midpoint", "200521030c030b", "200421030c030b"),
        ("order of the halves", "20072002590d00", "20072002570d00"),
        ("lower end", "200542017c21060c", "200542027c21060c"),
        ("upper end", "200521040b0c000b", "200621040b0c000b"),
    ],
}
# Both walks have a theorem `visit`. A change reaches only one of them.
EFFECT_WASM = {
    "visit": [
        ("absent root", "2006410047047f", "2006410147047f"),
        ("frame of the root", "ac2002510541000b", "ac2002520541000b"),
        ("first cell", "41ac016a410810fd17", "41a4016a410810fd17"),
        ("stale outer cursor", "28020021050c000b", "28020021060c000b"),
        ("next alternative", "41106a410410fd17", "41006a410410fd17"),
        ("searched set", "410d6a410410fd17", "41336a410410fd17"),
        ("searched root", "ac2006ac10", "ac2005ac10"),
    ],
    "decided": [
        ("test of the answer", "08420059450d00", "08420055450d00"),
        ("next cell", "41336a410410fd1741", "410d6a410410fd1741"),
        ("stale inner cursor", "280200ac21080c000b", "280200ac21090c000b"),
        ("found answer", "410121030c060b", "410021030c060b"),
    ],
    "shown": [("last answer", "410021030c000b", "410121030c000b")],
}


def check(folder):
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    record = json.loads((folder / "receipt.json").read_bytes())
    ir, root, source = checked_rows(folder)
    audit(folder, record, source)
    if record["function"] == "life_find":
        checked_find(ir, root)
        source_changes(folder, FIND_SOURCE, ("IntervalSource", "IntervalAnswer", "IntervalModel"))
        find_examples(folder)
    else:
        checked_effect(ir, root)
        runs(folder)
        source_changes(folder, EFFECT_SOURCE, ("EffectSource", "EffectAnswer", "EffectModel"))
        effect_examples(folder)
    for goal, cases in (FIND_WASM if record["function"] == "life_find" else EFFECT_WASM).items():
        reject_wasm(folder, record, cases, goal)
