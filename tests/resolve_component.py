"""Cross-check a table walk that stops at a row and then writes another table."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from trusted import capture, kernel

from branch_walks import check_examples
from closed_terms import ClosedBook
from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm


ROOT = Path(__file__).resolve().parents[1]
FAULT = "S.Fault{}"


def table(rows):
    """Quote rows. None is -1 in an i64 column."""
    row = lambda r: "[" + ",".join("Z.mask(64n)" if n is None else f"{n}n" for n in r) + "]"
    return "[" + ",".join(map(row, rows)) + "]"


def pair(value, *fields):
    record = "S.blank()"
    for key, field in reversed(fields):
        record = f"S.put({key}n,{field},{record})"
    return f"S.apply(~S.pair,S.bit({value}{{}}),{record})"


def fixture(goosew):
    """Compare the captured tree with the extracted model, including the final table."""
    source = ROOT / "tests/after_break.goose"
    text = "[1n,2n,1n,2n]"
    spans = table([[0, 1], [0, 2], [2, 4], [1, 3]])
    # Rows are kind, next, flag and value.
    nodes = [[0, 1, 0, 0], [0, 2, 1, 2], [2, 3, 6, 2], [1, None, 5, 3]]

    def case(nodes, before, value=None, after=None, names=True, changed=None):
        view = [(0, f"S.view({text})"), (1, f"S.table({spans})")] if names else []
        answer = lambda: pair(value, *view, (2, f"S.table({table(changed or nodes)})"), (3, f"S.table({table(after)})"))
        return (f"{text},{spans}," * names + f"{table(nodes)},{table(before)},0n", True,
                FAULT if value is None else answer())

    def number(nodes, answer):
        return f"{text},{spans},{table(nodes)},0n", True, answer

    cases = {
        "bind_name": [
            # The first row has a shorter span and the second is not eligible.
            case(nodes, [[9, 0, 7, 1]], True, [[3, 2, 2, 1]]),
            case(nodes, [[9, 0, 7, 3]], True, [[9, 3, 5, 3]]),
            case(nodes[:3] + [[2, None, 5, 3]], [[9, 0, 7, 3]], True, [[3, 3, 1, 3]]),
            case(nodes, [[9, 1, 7, 0]], False, [[9, 1, 7, 0]]),
            case(nodes, [[9, None, 7, 0]], False, [[9, None, 7, 0]]),
            case(nodes, [[9, 4, 7, 0]]),
            case(nodes, [[9, 0, 7, 4]]),
            case(nodes, []),
            case([[0, 0, 0, 0]], [[9, 0, 7, 1]]),  # cycle
        ],
        "stop_and_copy": [
            case(nodes, [[9, 8, 7, 1]], True, [[9, 1, 7, 1]], names=False),  # the loop condition
            case([[0, 1, 0, 0], [0, 0, 2, 0]], [[9, 8, 7, 6]], True, [[9, 1, 7, 1]], names=False),  # the break
            case([[0, None, 0, 0]], [[9, 8, 7, 6]], False, [[9, None, 7, None]], names=False),
            case(nodes, [], names=False),
            case([[0, 1, 0, 0]], [[9, 8, 7, 6]], names=False),
        ],
        "two_tables": [
            case([[0, 1, 0, 0], [0, None, 2, 5]], [[9, 8, 7, 6]], True, [[9, 8, 7, 1]], names=False,
                 changed=[[0, 1, 0, 1], [0, None, 2, 5]]),
            case([[0, None, 0, 0]], [[9, 8, 7, 6]], True, [[9, 8, 7, None]], names=False, changed=[[0, None, 0, None]]),
            case([[0, None, 0, 0]], [], names=False),
            case([[0, 0, 0, 0]], [[9, 8, 7, 6]], names=False),  # cycle
        ],
        "write_or_return": [
            case([[0, 1, 0, 0], [0, None, 2, 5]], [[9, 8, 7, 6]], False, [[9, 8, 4, 6]], names=False),
            case([[0, None, 0, 0]], [], True, [], names=False),  # nothing is written
            case([[0, None, 2, 0]], [], names=False),
            case([[0, 0, 0, 0]], [[9, 8, 7, 6]], names=False),  # cycle
        ],
        "nested_walk": [
            # Row 0 points at a chain without a 7, and row 1 at one with it.
            case([[0, 1, 0, 2], [0, 2, 0, 3], [0, None, 5, 0], [0, 4, 6, 0], [0, None, 7, 0]],
                 [[9, 0, 7, 6]], True, [[9, 0, 7, 1]], names=False),
            case([[0, None, 1, 0]], [[9, 0, 7, 6]], False, [[9, 0, 7, None]], names=False),
            case([[0, None, 1, 4]], [[9, 0, 7, 6]], names=False),
            case([[0, None, 1, 1], [0, 1, 1, 0]], [[9, 0, 7, 6]], names=False),  # inner cycle
        ],
        "scored": [
            number([[0, 1, 0, 0], [0, None, 1, 2]], "S.word(9n)"),
            number([[0, 1, 0, 0], [0, None, 0, 1]], "S.word(1n)"),
            number([[0, 1, 0, 0], [0, None, 1, 3]], "S.boundary(True{},0n)"),
            number([[0, 1, 0, 0], [0, None, 9, 1]], FAULT),
        ],
        "unequal": [
            number([[0, 1, 0, 0], [0, 2, 0, 3], [0, None, 0, 2]], "S.word(2n)"),
            number([[0, 1, 0, 3], [0, None, 0, 0]], "S.word(Z.mask(64n))"),
            number([[0, 9, 0, 0]], FAULT),
        ],
    }
    for name, rows in cases.items():
        out = subprocess.check_output([ROOT / "gooxedo", "goals", "--library", source, name],
                                      text=True, stderr=subprocess.DEVNULL)
        check_examples(Path(out.splitlines()[-1]), rows, model=True, evaluate=True)
    ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source]))
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    refused = {
        "wrong_mask": ("expected an integer or Boolean column assignment",) * 2,
    }
    for name, (reason, message) in refused.items():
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
    model = subprocess.run([ROOT / "gooxedo", "model", "--library", source, "early_write"], capture_output=True, text=True)
    assert model.returncode and "write to a read-only record projection" in model.stderr, model
    print("Refused", len(refused) + 1, "other writes around a table walk")


def examples(folder):
    """Every guard, a match, padding, both flags and the rejected inputs."""
    text = "[5n,6n,5n,6n,7n]"
    ident = lambda start, end, key: [0, start, end, key, 0, 0, 0, 1]
    tokens = [[0, 0, 2], [0, 2, 4], [0, 4, 5], [0, 0, 0], ident(0, 1, 7), ident(1, 3, 7), [0, 3, 6]]
    root = "[0n,Z.weight(43n),5n,0n,1n]"

    def field(token, following, ty=3, flags="0n"):
        link = "Z.mask(32n)" if following is None else f"{following}n"
        kind = "Z.mask(32n)" if ty is None else f"{ty}n"
        return f"[0n,{flags},9n,{token}n,0n,0n,{link},0n,0n,0n,{kind}]"

    pad, const = "Z.weight(19n)", "2n"
    symbol = lambda token, ty=77, flags=15, component=None: [token, ty, 0, 0, 0, flags, 0, 0, 0, 0, 0, 0, 0, component]
    owner = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, None, None]
    kind = [8, 0, 0, 0, 0, 0, 0, 0]

    def case(fields, before, value=None, after=None, allowed=True, types=(kind,), tokens=tokens):
        nodes = f"[{','.join([root, *fields])}]"
        view = lambda rows: ((0, f"S.view({text})"), (3, f"S.table({table(tokens)})"), (4, f"S.table({nodes})"),
                             (5, f"S.table({table(types)})"), (11, f"S.table({table(rows)})"))
        return (f"{text},{table(tokens)},{nodes},{table(types)},{table(before)},1n", allowed,
                FAULT if value is None else pair(value, *view(after)))

    def bound(token, component, ty=3, flags=15):
        return [owner, symbol(token, ty, flags, component)]

    old = lambda token: [owner, symbol(token)]
    fields = [field(2, 2), field(1, 3, 4, pad), field(1, 4, 5, const), field(4, None, 6)]
    valid = tokens[:6]
    bad = dict(allowed=False)
    check_examples(folder, [
        case(fields, old(0), True, bound(0, 3, 5, 7), tokens=valid),
        case(fields, old(2), True, bound(2, 1), tokens=valid),
        case(fields, old(5), True, bound(5, 4, 6), tokens=valid),
        case(fields, old(3), False, old(3), tokens=valid),
        case(fields, old(2), True, bound(2, 1, flags=7), types=[[8, 0, 0, 0, 0, 4, 0, 0]], tokens=valid),
        case([field(2, None, None)], old(2), False, old(2), tokens=valid),
        case(fields, old(2), False, old(2), types=[[7]], tokens=tokens),
        case(fields, old(2), False, old(2), types=[[8, 0, 0, 0, 0, 0, 0, None]], tokens=valid),
        case(fields, [owner, symbol(2, component=0)], True, [owner, symbol(2, component=0)], types=()),
        case(fields, [owner], **bad),
        case(fields, old(2), types=(), **bad),
        case(fields, old(2), types=[[8, 0, 0, 9]], **bad),
        # The condition covers every token and link, even an unused one.
        case(fields, old(2), True, bound(2, 1), **bad),
        case([field(2, 9)], old(2), True, bound(2, 1), tokens=valid, **bad),
        case([field(2, 9)], old(1), tokens=valid, **bad),
        case([field(2, 1)], old(1), tokens=valid, **bad),  # cycle
    ], evaluate=True)


def borrowed_tables(folder):
    """Run the machine on closed tables, then let the callee read the written table."""
    text, tokens = "[5n,6n,5n]", table([[0, 0, 2], [0, 2, 3], [0, 0, 2]])
    nodes = "[[0n,Z.weight(43n),5n,0n,1n],[0n,0n,9n,1n,0n,0n,2n,0n,0n,0n,3n],[0n,0n,9n,2n,0n,0n,Z.mask(32n),0n,0n,0n,4n]]"
    types = table([[8]])
    symbols = table([[0] * 12 + [None, None], [0, 77, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, None]] + [[]] * 2)
    args = f"{text},{tokens},{nodes},{types},{symbols},1n"
    record = (f"S.put(0n,S.view({text}),S.put(3n,S.table({tokens}),S.put(4n,S.table({nodes}),"
              f"S.put(5n,S.table({types}),S.put(11n,S.table({symbols}),S.blank())))))")
    addresses = ",".join(f"{16 * i}n" for i in range(1, 12))
    terms = f"""import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T

def source() -> S.Value:
  G.eval(C.tree(),C.inputs({args}),S.Modulo{{64n}})

def target() -> S.Value:
  W.search_framed(T.code(),T.inputs({args},{addresses}),64n,{symbols},11n,{record},{nodes})
"""
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        (case / "Cases.bend").write_text(terms)
        path = case / "Target.bend"
        original = path.read_text().partition("\nlaw execution")[0]
        start = original.index("def callee127()")
        # The first field offset in the comparison selects the token table.
        at = original.index("W.Small32{12n}", start)
        changed = original[:at] + "W.Small32{48n}" + original[at + len("W.Small32{12n}"):]
        original, changed = (re.sub(r"(?ms)^(law|def) encoding\w*.*?(?=^(?:law|def) (?!encoding)|\Z)", "", x)
                             for x in (original, changed))
        for body, faults in ((original, False), (changed, True)):
            path.write_text(body)
            subprocess.run(["bend", "Cases.bend", "-o", "Cases.bendtt"], check=True, cwd=case)
            sys.setrecursionlimit(20000)  # the quoted code is one nested term
            book = ClosedBook((case / "Cases.bendtt").read_text())
            source, target = (book.quote(book.invoke(name, ())).pretty() for name in ("source", "target"))
            assert source.startswith("S.Good{S.Pair{S.Bit{True{}}")
            assert target == (FAULT if faults else source), target
    print("Trapped a comparison that reads the table written after the loop")


def runner(folder, record, source):
    """The statement has to use the machine that hides the written table."""
    proof = (folder / "Proof.bendtt").read_text()
    rules = kernel.read_contracts(folder / "contracts.json", source.evidence)
    root = source.evidence["functions"][0]
    assert root["search"] is True
    walk = capture.walk_parameter(root)
    statement = lambda book, breaks: kernel.exact_checks(book, record["signature"], record["wasm"], rules, None,
                                                         walk, breaks=breaks)
    statement(proof, True)
    for book, breaks in ((proof, False), (proof.replace("Wasm_3a_search__framed", "Wasm_3a_walk__framed"), True)):
        try:
            statement(book, breaks)
        except ValueError as exc:
            assert "statement in BendTT" in str(exc), exc
        else:
            raise AssertionError("accepted a different machine for the search")
    print("Rejected two execution statements with the wrong machine")


def source_changes(folder, ir, root, source):
    """Change the exit, the predicate, each guard and each write after the loop."""
    nodes = ir["nodes"]
    function = nodes[root]
    owner = nodes[function["first"]]["symbol"]
    loop, = (n for n in nodes.values() if n["kind"] == 28 and n["next"] >= 0
             and any(m["kind"] == 34 and m["symbol"] == n["id"] for m in nodes.values()))
    guard = nodes[nodes[loop["right"]]["first"]]
    leave = nodes[nodes[guard["right"]]["first"]]
    step = nodes[guard["next"]]
    cursor = nodes[step["left"]]["symbol"]
    miss = nodes[loop["next"]]
    component = nodes[miss["next"]]
    kind = nodes[component["next"]]
    locked = nodes[kind["next"]]
    clear = nodes[nodes[locked["right"]]["first"]]
    mask = nodes[clear["right"]]
    assert [n["kind"] for n in (leave, component, kind, locked, clear, mask)] == [34, 36, 36, 27, 36, 18]
    changes = [(leave, "symbol", root), (leave, "kind", 35), (leave, "type_id", 1), (leave, "next", step["id"]),
               (guard, "third", guard["right"]), (loop, "third", guard["right"]),
               (nodes[step["left"]], "symbol", owner), (nodes[component["right"]], "symbol", -1),
               (nodes[component["left"]], "symbol", nodes[nodes[kind["right"]]["id"]]["symbol"]),
               (component, "integer", 27), (kind, "integer", 32), (clear, "integer", 30), (clear, "integer", 36),
               (mask, "integer", 49), (mask, "type_id", 4), (mask, "left", -1),
               (locked, "third", locked["right"]), (locked, "type_id", 1),
               (component, "coerced_type", 1), (component, "symbol", cursor)]
    reject_ir(ir, root, changes)
    # An empty branch is a different procedure. It must not pass for the original.
    reject_stale_source(folder, ir, root, source, [(nodes[locked["right"]], "first", -1)])


def check(folder):
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    record = json.loads((folder / "receipt.json").read_bytes())
    ir, root, source = checked_rows(folder)
    runner(folder, record, source)
    source_changes(folder, ir, root, source)
    examples(folder)
    borrowed_tables(folder)
    reject_wasm(folder, record, [
        ("structure size", "41386a410810fd17", "41286a410810fd17"),
        ("resolved symbol", "0d010b41012102", "0d010b41002102"),
        ("first field", "41186a410410fd17410410fd17280200210423", "411c6a410410fd17410410fd17280200210423"),
    ], "enter")
    reject_wasm(folder, record, [
        ("next field", "41206a410410fd17410410fd1728020021040c", "41186a410410fd17410410fd1728020021040c"),
    ], "step")
    reject_wasm(folder, record, [
        ("padding", "428080208342005104", "428080208342005204"),
        ("compared name", "41146a410410fd17410410fd17280200ac2003", "41106a410410fd17410410fd17280200ac2003"),
        ("missing field type", "41306a410410fd17410410fd172802004100480b", "41206a410410fd17410410fd172802004100480b"),
        ("component column", "41e8006a410810fd1721032004ac", "41e0006a410810fd1721032004ac"),
        ("unsigned component", "2004ac21082003410810fd17", "2004ad21082003410810fd17"),
        ("type column", "41f00010fd1741086a410810fd172103", "41f00010fd1741106a410810fd172103"),
        ("constant field", "420283420052047f", "420183420052047f"),
        ("constant type", "4204834200520b", "4202834200520b"),
        ("mutable flag", "42778321", "42778421"),
    ], "stop")
    reject_wasm(folder, record, [("break target", "450d002005240b0c02", "450d002005240b0c01")], "returned0")
