"""Cross-check a table walk that stops at a row and then writes another table."""
import json
from pathlib import Path
import subprocess

from trusted import capture

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm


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

    def case(nodes, before, value=None, after=None, names=True):
        view = [(0, f"S.view({text})"), (1, f"S.table({spans})")] if names else []
        answer = lambda: pair(value, *view, (2, f"S.table({table(nodes)})"), (3, f"S.table({table(after)})"))
        return (f"{text},{spans}," * names + f"{table(nodes)},{table(before)},0n", True,
                FAULT if value is None else answer())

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
    }
    for name, rows in cases.items():
        out = subprocess.check_output([ROOT / "gooxedo", "goals", "--library", source, name],
                                      text=True, stderr=subprocess.DEVNULL)
        check_examples(Path(out.splitlines()[-1]), rows, model=True, evaluate=True)
    ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source]))
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    refused = {
        "two_tables": ("expected writes to one table after a walk", None),
        "wrong_mask": ("expected an i32, u32 or i64 column assignment",) * 2,
        "write_or_return": ("expected a single return in a guard after a",) * 2,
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
    print("Refused", len(refused), "other writes after a table walk")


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


def source_changes(ir, root):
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
               (locked, "third", locked["right"]), (locked, "type_id", 1), (nodes[locked["right"]], "first", -1),
               (component, "coerced_type", 1), (component, "symbol", cursor)]
    reject_ir(ir, root, changes)


def check(folder):
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    record = json.loads((folder / "receipt.json").read_bytes())
    ir, root, _ = checked_rows(folder)
    source_changes(ir, root)
    examples(folder)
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
