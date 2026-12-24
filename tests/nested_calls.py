"""Check recursion inside a table walk and in the expression after it, under a depth cutoff."""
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


def cells(rows):
    """Quote rows. None is -1 in an i64 column."""
    row = lambda r: "[" + ",".join("Z.mask(64n)" if n is None else f"{n}n" for n in r) + "]"
    return "[" + ",".join(map(row, rows)) + "]"


def answer(value):
    return "S.Fault{}" if value is None else f"S.bit({value}{{}})"


def fixture(goosew):
    """Compare the captured tree with the extracted model on other shapes of nested calls."""
    source = Path(__file__).with_suffix(".goose")
    end = None

    def reaches(nodes, value, goal=7, depth=0, node=0):
        node = "Z.mask(64n)" if node is None else f"{node}n"
        return f"{cells(nodes)},{node},{goal}n,{depth}n", True, answer(value)

    def weighs(nodes, value, left=1, right=1, depth=0):
        return f"{cells(nodes)},0n,{left}n,{right}n,{depth}n", True, answer(value)

    def first(nodes, value):
        return f"{cells(nodes)},0n,7n,0n", True, answer(value)

    # Rows are kind, first, next and other.
    chain = [[0, 1, end, end], [0, end, end, 2], [7, end, end, end]]
    cases = {
        "reaches": [
            reaches(chain, True),
            reaches(chain, False, depth=1),  # the cutoff is before the match
            reaches(chain[1:2] * 2 + chain[2:], True, node=1),
            reaches(chain, False, goal=8),
            reaches(chain, False, node=None),
            reaches(chain, None, node=3),
            reaches([[0, 1, end, end], [0, end, 2, end], [0, end, 3, end], [7, end, end, end]], True),
            reaches([[0, 1, end, 5], [7, end, 5, end]], True),  # a match before both broken links
            reaches([[0, 1, end, 5], [0, end, end, end]], None),
            reaches([[0, 1, end, end], [0, end, 1, end]], None),  # sibling cycle
            reaches([[0, 1, end, end], [0, end, 1, 2], [7, end, end, end]], True),
            reaches([[0, end, end, 0]], False),  # a self link ends at the cutoff
        ],
        "weighs": [
            weighs([[1, 1, end, end], [1, end, end, end]], True),
            weighs([[2, 1, end, end], [1, end, end, end]], False),
            weighs([[2, 1, end, end], [9, end, end, end]], True),
            weighs([[1, end, end, end]], True),
            weighs([[1, end, end, end]], False, right=2),
            weighs([[1, end, 5, end]], None),
            weighs([[2, end, 5, end]], False),  # the second call never runs
        ],
        "call_first": [
            first([[0, 1, end, end], [7, end, end, end]], True),
            first([[0, end, end, 1], [7, end, end, end]], True),
            first([[0, end, 1, end], [8, end, end, end]], True),  # the second call looks for the next number
            first([[0, end, 1, end], [7, end, end, end]], False),
            first([[0, 5, end, 1], [7, end, end, end]], True),  # a match before the broken link
            first([[0, 1, end, 5], [7, end, end, end]], None),
            first([[0, 1, end, end], [0, end, 1, end]], None),  # sibling cycle
            first([[0, end, end, 0]], False),
        ],
        # Without a cutoff on the last argument, the rows bound the calls.
        "no_cutoff": [
            first(chain, False),
            first([[0, 1, end, end], [0, end, 1, end]], None),  # sibling cycle
            first([[0, end, end, 0]], None),
            first([[0, 5, end, end]], None),
        ],
        "other_cutoff": [  # its depth comes before the goal
            reaches(chain, False, goal=0),
            reaches([[0, end, end, 5]], None, goal=0),
            reaches([[0, end, end, 5]], False, goal=3),
            reaches([[0, end, end, 0]], None, goal=0),  # one row allows two calls, and the cutoff needs more
        ],
        "both_tests": [first(chain, None)],  # a negative link still reads a row
    }
    sys.setrecursionlimit(20000)  # the expanded recursion is one nested term
    for name, rows in cases.items():
        out = subprocess.check_output([ROOT / "gooxedo", "goals", "--library", source, name],
                                      text=True, stderr=subprocess.DEVNULL)
        check_examples(Path(out.splitlines()[-1]), rows, model=True, evaluate=True, predicate=True)
    ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source]))
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    refused = {
        "only_inside": (None, "expected nested calls in the walk and outside it"),
        "only_before": (None, "expected nested calls in the walk and outside it"),
        "first_link": (None, "nested call in the first link of the walk"),
        "swaps": ("an argument reads a slot that the call binds", None),
        "two_answers": ("expected the same answer from every guard", None),
    }
    for name, (reason, message) in refused.items():
        if reason is not None:
            try:
                capture.capture_root(ir, roots[name])
            except ValueError as exc:
                assert reason in str(exc), (name, exc)
            else:
                raise AssertionError(f"captured {name}")
        if message is not None:
            model = subprocess.run([ROOT / "gooxedo", "model", "--library", source, name],
                                   capture_output=True, text=True)
            assert model.returncode and message in model.stderr, model
    print("Refused", len(refused), "other recursive walks")


def examples(folder):
    """Every kind of match, an early answer, the cutoff and the tables that the condition rejects."""
    end = None

    def node(kind=0, symbol=0, first=end, following=end, left=end, right=end, third=end):
        # Links and names are i32 columns.
        value = lambda n: "Z.mask(32n)" if n is None else f"{n}n"
        row = [0, 0, kind, 0, first, 0, following, left, right, third, 0, symbol]
        return "[" + ",".join(map(value, row)) + "]"

    def case(nodes, value, allowed=True, symbol="7n", depth="0n", start="0n"):
        return f"[{','.join(nodes)}],{start},{symbol},{depth}", allowed, answer(value)

    variable, name = 10, node(17, 7)
    bound = node(variable, 7)
    near = dict(depth="126n")
    sys.setrecursionlimit(20000)  # the expanded recursion is one nested term
    check_examples(folder, [
        case([bound], True, **near),
        case([node(17, 7)], False, **near),
        *[case([node(kind, 7, 1), bound], False, **near) for kind in (3, 43, 1)],
        case([node(variable, 1, 1), name], True, **near),  # only the child has the name
        case([node(17, 1, 1), name], False, **near),
        *[case([node(17, 1, **{link: 1}), bound], True, **near) for link in ("first", "left", "right", "third")],
        case([node(17, 1, following=1), bound], False, **near),
        case([node(17, 1, 1), node(following=2), bound], True, **near),
        # The depth of the last call that still runs, and the next one.
        case([node(left=1), node(right=2), bound], True, **near),
        case([node(left=1), node(right=2), node(third=3), bound], False, **near),
        case([node(left=0)], False, **near),
        case([], False, start="Z.mask(64n)", **near),
        case([bound], False, depth="129n"),
        case([bound], False, depth="Z.weight(62n)"),
        case([node(variable, end)], True, symbol="Z.mask(64n)", **near),
        case([node(variable, end)], False, symbol="Z.mask(32n)", **near),
        # The condition covers every row, even if the search stops first.
        case([bound], True, False, depth="Z.mask(64n)"),
        case([], None, False, **near),
        case([node(17, 1, 1, right=5), bound], True, False, **near),
        case([node(17, 1, right=5), bound], None, False, **near),
        case([node(17, 1, 1), node(following=1)], None, False, **near),  # sibling cycle
        case([node(17, 1, 1), node(following=1, left=2), bound], True, False, **near),
    ], evaluate=True)


def condition(folder):
    """The proof has to name the captured links, and each one must be a field of the row."""
    _, _, captured = checked_rows(folder)
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    path = rules[0]["requires"][2][2]
    assert path[0] == "child-lists"
    parse = lambda: contracts.parse_contracts(json.dumps(rules).encode(), captured.evidence)
    parse().audit(proof, kernel.contract_nat, kernel.constructor)
    accepted = [(2, "symbol"), (3, "symbol"), (4, []), (4, ["left", "right"]), (4, ["right", "left", "third"])]
    refused = [(1, ["param", "p"]), (1, ["param", "node"]), (2, "integer"), (2, "absent"), (3, "kind_"),
               (2, "next"), (3, "first"), (4, "left"), (4, ["left", "left"]), (4, ["left", 3]), (4, ["flags"])]
    for index, wrong in accepted + refused:
        previous, path[index] = path[index], wrong
        try:
            request = parse()
        except ValueError:
            assert (index, wrong) in refused, (index, wrong)
        else:
            assert (index, wrong) in accepted, (index, wrong)
            try:
                request.audit(proof, kernel.contract_nat, kernel.constructor)
            except ValueError as exc:
                assert "in BendTT" in str(exc), exc
            else:
                raise AssertionError(f"accepted a proof of another condition {wrong}")
        path[index] = previous
    print("Rejected", len(accepted + refused), "changed link conditions")


def runner(folder, record, source):
    """The execution statement fixes the arity, the cutoff and the table that bounds each walk."""
    proof = (folder / "Proof.bendtt").read_text()
    rules = kernel.read_contracts(folder / "contracts.json", source.evidence)
    root = source.evidence["functions"][0]
    walk = capture.walk_parameter(root)
    plan = {**root["nest"], "params": root["params"]}
    statement = lambda book, nest: kernel.exact_checks(book, record["signature"], record["wasm"], rules, None,
                                                       walk, nest=nest)
    statement(proof, plan)
    changes = [(proof, {**plan, "limit": plan["limit"] - 1}), (proof, {**plan, "params": plan["params"][1:]}),
               (proof, None), (proof.replace("Wasm_3a_nested__calls", "Wasm_3a_search"), plan)]
    for book, nest in changes:
        try:
            statement(book, nest)
        except ValueError as exc:
            assert "statement in BendTT" in str(exc), exc
        else:
            raise AssertionError("accepted another execution statement")
    data = (folder / "Module.wasm").read_bytes()
    target = record["wasm"]
    calls = target["calls"]
    main = target["function_index"]
    assert calls.count([main, 4]) == 4
    first = calls.index([main, 4])
    missing = calls[:first] + calls[first + 1:]
    signature = {**root, "parameters": source.parameters, "memory": source.memory}
    links = lambda meta: kernel.audit_links(proof, data, meta)

    def inputs(meta, **change):
        evidence = {**source.evidence, "functions": [{**root, **change}]}
        kernel.audit_inputs(proof, signature, evidence, root["function"], meta)

    links(target)
    inputs(target)
    wrong = "wrong nested receiver, depth limit or traversal"
    nest = root["nest"]
    audits = [
        ("wrong arity", links, missing + [[main, 3]], {}),
        ("recursive function binding", links, [c for c in calls if c != [main, 4]] + [[main, 4]], {}),
        (wrong, inputs, missing, {}),
        (wrong, inputs, calls + [[main, 4]], {}),
        (wrong, inputs, calls, {"nest": {**nest, "limit": 1}}),
        (wrong, inputs, calls, {"nest": {**nest, "limit": 1027}}),
        (wrong, inputs, calls, {"nest": {**nest, "calls": nest["calls"][:1] * 4}}),
        (wrong, inputs, calls, {"walk": [1, 4]}),
    ]
    for reason, audit, changed, entry in audits:
        try:
            audit({**target, "calls": changed}, **entry)
        except ValueError as exc:
            assert reason in str(exc), (reason, exc)
        else:
            raise AssertionError(f"accepted {reason}")
    print("Rejected", len(changes) + len(audits), "changed execution statements and call lists")


def source_changes(folder):
    """Change one term of the captured tree at a time. The source proof has to fail."""
    call = lambda link: f"G.Let{{1n, G.Widen32{{G.Member{{4n, {link}n}}}}, G.Let{{2n, G.Name{{2n}}, G.Let{{3n, "
    deeper = "G.Compute{S.Plus{}, False{}, G.Name{3n}, G.Integer{1n}}"
    changes = [
        ("a tail link", call(7), call(8)),
        ("the last tail link", call(9), call(7)),
        ("a tail depth", call(8) + deeper, call(8) + "G.Name{3n}"),
        ("the child", "G.Let{1n, G.Widen32{G.Name{5n}}", "G.Let{1n, G.Name{1n}"),
        ("the child depth", "G.Let{1n, G.Widen32{G.Name{5n}}, G.Let{2n, G.Name{2n}, G.Let{3n, " + deeper,
         "G.Let{1n, G.Widen32{G.Name{5n}}, G.Let{2n, G.Name{2n}, G.Let{3n, G.Name{3n}"),
        ("the next sibling", "G.Pair{G.Widen32{G.Name{5n}}, G.Integer{6n}}", "G.Pair{G.Widen32{G.Name{5n}}, G.Integer{7n}}"),
        ("the child name", "G.Pair{G.Widen32{G.Name{5n}}, G.Integer{11n}}", "G.Pair{G.Widen32{G.Name{5n}}, G.Integer{10n}}"),
        ("the early answer", "G.Constant{3n, 10n}}}, G.Boolean{True{}}", "G.Constant{3n, 10n}}}, G.Boolean{False{}}"),
        ("the cutoff", "G.Integer{128n}", "G.Integer{127n}"),
        ("the nested call limit", "G.Deep{0n, 4n, 130n", "G.Deep{0n, 4n, 129n"),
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
            assert run.returncode and where and where[0] in ("NestSource", "NestAnswer"), (label, (run.stdout + run.stderr)[-500:])
    print("Rejected", len(changes), "changes to the captured recursion")


def checked_source(ir, root, nested):
    """The capture rejects calls that leave the shape of the recursion."""
    nodes = ir["nodes"]
    function = nodes[root]
    owner = nodes[function["first"]]
    calls = [nodes[i] for i in nested]
    assert len(calls) == 4
    guard = nodes[nodes[function["right"]]["first"]]
    loop, = (n for n in nodes.values() if n["kind"] == 28 and root < n["id"] < root + 200)
    named = nodes[nodes[loop["right"]]["first"]]
    nested = nodes[named["next"]]
    advance = nodes[nested["next"]]
    changes = [(guard, "third", guard["right"]), (guard, "kind", 28), (loop, "third", guard["right"]),
               (named, "third", guard["right"]), (nested, "type_id", 1), (advance, "integer", 27),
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
    load = "6a410410fd17410410fd17280200ac2002200342017c"
    symbol = "6a410410fd17410410fd17280200ac200251047f"
    reject_wasm(folder, record, [("cutoff", "428001570d01", "42ff00570d01")], "enter")
    reject_wasm(folder, record, [
        ("early symbol", "4134" + symbol, "4130" + symbol),
        ("early kind", "ac420a51054100", "ac420b51054100"),
        ("early answer", "41000b450d00410121", "41000b450d00410021"),
        ("child row", "2007ac2002200342017c", "2007ad2002200342017c"),
        ("child symbol", "2007ac2002200342017c", "2007ac2003200342017c"),
        ("child depth", "2007ac2002200342017c", "2007ac2002200342007c"),
    ], "visit")
    reject_wasm(folder, record, [
        ("next sibling", "41206a410410fd17410410fd1728020021070c", "41246a410410fd17410410fd1728020021070c"),
    ], "move")
    reject_wasm(folder, record, [
        ("left link", "4124" + load, "4128" + load),
        ("left depth", "4124" + load, "4124" + load[:-4] + "027c"),
    ], "first")
    reject_wasm(folder, record, [("third link", "412c" + load, "4128" + load)], "third")
    reject_wasm(folder, record, [("tail answer", "047f4101052000200641c00010fd174128", "047f4100052000200641c00010fd174128")], "yes")
