"""Exercise the loop of check_copy_roots, whose visits change the receiver."""
import json
from pathlib import Path
import re
import sys

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from root_append import MINUS, interpret, reached, receiver, tables, word
from trusted import capture, wasm
from trusted.layout import Reader


# Key 0 lists the rows 3, 1, 0 and key 1 the rows 2, 0. Key 2 is empty.
# Key -1 has row 4, which is in no other list.
ROOTS = [[0, 5, 0, MINUS], [0, 6, 1, 0], [1, 7, 0, 0], [0, 7, 0, 1], [MINUS, 5, 1, MINUS]]
NODES = [3, 2]
SYMBOLS = [4]


def model(destination, source, given=(ROOTS, NODES, SYMBOLS), *, stop=True, share=True,
          columns=(1, 2), swap=False):
    """Return the tables after the copy, or after one of its changes."""
    roots, nodes, symbols = ([list(r) for r in given[0]], *map(list, given[1:]))

    def place(key):
        return (nodes, key) if key >= 0 else (symbols, -1 - key)

    def head(key):
        cells, at = place(key)
        return signed(cells[at]) if at < len(cells) else -1

    def publish(key, row):
        cells, at = place(key)
        cells.extend([MINUS] * (at + 1 - len(cells)))
        cells[at] = row

    def add(key, root, kind):
        at = head(key)
        while at >= 0:
            if roots[at][1:3] == [root, kind]:
                return
            at = signed(roots[at][3])
        roots.append([key & MINUS, root, kind, head(key) & MINUS])
        publish(key, len(roots) - 1)

    first, last = head(source), head(destination)
    if first < 0 or first == last:
        return receiver(roots, nodes, symbols)
    if last < 0 and share:
        publish(destination, first)
        return receiver(roots, nodes, symbols)
    at = first
    while at >= 0 and not (stop and at == last):
        row = list(roots[at])
        cells = [row[i] for i in columns]
        at = signed(row[3])
        add(destination, *(reversed(cells) if swap else cells))
    return receiver(roots, nodes, symbols)


def signed(cell):
    return cell - (1 << 32) if cell >> 31 else cell


def arguments(destination, source, given=(ROOTS, NODES, SYMBOLS)):
    return f"{tables(*given)},{word(destination)},{word(source)}"


def check_bodies(folder, record):
    """Interpret changed copies of the complete body on one small receiver."""
    target = record["wasm"]
    body = (folder / "Module.wasm").read_bytes()[target["instruction_offset"]:target["end_offset"]]

    def change(*edits):
        code = body
        for old, new in edits:
            old, new = bytes.fromhex(old), bytes.fromhex(new)
            assert code.count(old) == 1, (old.hex(), code.count(old))
            code = code.replace(old, new)
        return code

    kept = receiver(ROOTS, NODES, SYMBOLS)
    top = "034020034200530d01"
    shared = "20032004510d01"
    call = "200020012005200610eb03"
    root = "6a410410fd17410410fd17280200ac2105"
    kind = "6a410410fd17410410fd17280200ac2106"
    link = "6a410410fd17410410fd17280200ac2103"
    back = call + "0c000b0b"
    pool = "200041881410fd17418c016a411810fd17411810fd17280208"
    leaves = back + "0c000b0b"
    cases = [
        ("three rows into another list", change(), (1, 0), model(1, 0)),
        ("a shared tail", change(), (0, 1), model(0, 1)),
        ("a list of a symbol", change(), (-1, 0), model(-1, 0)),
        ("an empty destination", change(), (2, 0), model(2, 0)),
        ("an empty destination beyond the symbols", change(), (-3, 0), model(-3, 0)),
        ("an empty source", change(), (0, 2), kept),
        ("the same list", change(), (0, 0), kept),
        # A changed body that stays inside the rules gets its own result.
        ("copying where it should share", change(("20044200590d00", "20044200530d00")), (2, 0),
         model(2, 0, share=False)),
        ("sharing where it should copy", change(("20044200590d00", "20044200530d00")), (1, 0),
         receiver(ROOTS, [3, 3], SYMBOLS)),
        ("no stop at the shared tail", change((shared, "")), (1, 0), model(1, 0, stop=False)),
        ("a stop at every other row", change((shared, "20032004520d01")), (1, 0), kept),
        ("the kind as the root", change(("4104" + root, "4108" + root)), (1, 0), model(1, 0, columns=(2, 2))),
        ("the cells in another order", change((call, "200020012006200510eb03")), (1, 0),
         model(1, 0, swap=True)),
        ("no update", change((call, "")), (1, 0), kept),
        ("one row twice", change((call, call * 2)), (1, 0), model(1, 0)),
        ("the wrong receiver list", change((call, "200020022005200610eb03")), (1, 0), kept),
        ("no comparison of the heads", change(("20042003520d00", "41010d00")), (0, 0), kept),
        ("opposite comparison of the heads", change(("20042003520d00", "20042003510d00")), (1, 0), kept),
        # The code after the loop runs once.
        ("a shared head after the loop", change((leaves, call + "0c000b0b" + "20002001200210ea03" + "0c000b0b")), (1, 0),
         receiver([*ROOTS, [1, 6, 1, 2]], [3, 0], SYMBOLS)),
        # Every other body must have no result.
        ("a visit that falls out of the loop", change((back, call + "0b0b")), (1, 0), None),
        ("an equality with the constant -1", change(("20042003520d00", "20042003510d00")), (2, 0), None),
        ("a cursor that never moves", change((link, link[:-4] + "1a")), (1, 0), None),
        ("a link that never ends", change(("410c" + link, "4100" + link)), (1, 0), None),
        ("no test of the end", change((top, "0340")), (1, 0), None),
        ("a test that restarts the loop", change((top, top[:-2] + "00")), (1, 0), None),
        ("a cell of the previous visit", change((top, top + "200542017c1a200521" "05")), (1, 0), None),
        ("a cell kept from the previous visit", change((call, "200020012005200710eb03"),
                                                        (top, top + "2007210620062107")), (1, 0), None),
        ("a store in the visit", change((back, call + "20002001a73602040c000b0b")), (1, 0), None),
        ("a frame kept in the visit", change((back, call + "230041106b24000c000b0b")), (1, 0), None),
        # The space check has no update after it, so the visit leaves it open.
        ("an unused space check in the visit", change((back, call + "4210" + pool + pool + "2802006bad561a" + "0c000b0b")),
         (1, 0), None),
        ("a cleared arena cursor", change((back, call + "410024010c000b0b")), (1, 0), None),
        ("a cell of the last visit after the loop", change(
            (leaves, call + "0c000b0b" + "2000200120052006" "10eb030c000b0b")), (1, 0), None),
        ("the cursor after the loop", change(
            (leaves, call + "0c000b0b" + "20002001200310ea030c000b0b")), (1, 0), None),
    ]
    links = record["signature"]["lists"]
    arities = dict(target["calls"])
    terms = ["import Base", "import ./Wasm.bend as W", "import ./Semantics.bend as S",
             "import ./Signed.bend as Z", "import ./Target.bend as Target"]
    for i, (_, code, args, _) in enumerate(cases):
        images = wasm.Static(set(), set(), False, set(), None)
        quoted = wasm.Body.read(Reader(code), arities.get, [], images, False).declaration(None)
        quoted = quoted.split("law encoding")[0].replace("def code()", f"def code{i}()")
        terms += [quoted.replace(" callee", " Target.callee").replace("{callee", "{Target.callee"),
                  f"def answer{i}() -> S.Value:\n"
                  f"  W.run_lists(code{i}(),Target.inputs({arguments(*args)},0n,0n,0n,0n),64n,{links}n)\n"]
    interpret(folder, terms, cases)
    print("Interpreted", len(cases), "bodies with a list walk that updates its receiver")


def check_sources(folder):
    """Reject changed nodes of the loop and of the void calls around it."""
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    changes = []

    def change(node, *edits):
        changes.extend((node, key, wrong) for key, wrong in edits)

    loop, = (n for n in nodes.values() if n["kind"] == 28 and n["id"] in reached(nodes, root))
    both = nodes[loop["left"]]
    limit, stop = nodes[both["left"]], nodes[both["right"]]
    first = nodes[nodes[loop["right"]]["first"]]
    second = nodes[first["next"]]
    step = nodes[second["next"]]
    call = nodes[step["next"]]
    change(loop, ("kind", 27), ("right", nodes[loop["right"]]["first"]))
    change(both, ("integer", 51), ("left", both["right"]))
    change(limit, ("integer", 41), ("left", limit["right"]))
    change(stop, ("integer", 37), ("type_id", 5))
    change(first, ("next", step["id"]), ("right", nodes[first["right"]]["left"]))
    change(second, ("next", call["id"]))
    change(step, ("integer", 37), ("left", nodes[step["right"]]["left"]))
    change(call, ("kind", 21), ("symbol", first["symbol"]))
    reject_ir(ir, root, changes)
    # The procedure rule can read either a different guard or a loop
    # without the call to check_add_root. Neither matches this source.
    reject_stale_source(folder, ir, root, original, [(loop, "left", both["right"]), (step, "next", -1)])
    guard = loop["left"]
    loop["left"] = both["right"]
    try:
        capture.project_root(ir, root)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a list walk without its nonnegative guard")
    finally:
        loop["left"] = guard
    check_cursor(ir, root, loop, nodes[nodes[both["left"]]["left"]])


def check_cursor(ir, root, loop, cursor):
    """Only the statement rule can pass a changed cursor to a later call."""
    nodes = ir["nodes"]
    last, = (n for n in nodes.values() if n["kind"] == 33 and n["first"] == loop["id"])
    before, = (n for n in nodes.values() if n["next"] == last["id"])
    guards = [n for n in nodes.values() if n["kind"] == 11 and n["type_id"] == -1 and n["id"] in reached(nodes, root)]
    share, = (nodes[n["first"]] for n in guards if nodes[n["first"]]["kind"] == 20)
    ends = share["next"]
    row = nodes[nodes[nodes[share["first"]]["next"]]["next"]]
    before["next"], loop["next"], last["first"], share["next"] = loop["id"], last["id"], share["id"], -1
    # The guard that held the call keeps only its return.
    block, = (n for n in guards if n["first"] == share["id"])
    block["first"] = ends
    assert "G.Relay{" in capture.project_root(ir, root).definitions[-1]
    row["symbol"], row["token"], row["integer"] = (cursor[k] for k in ("symbol", "token", "integer"))
    try:
        capture.project_root(ir, root)
    except ValueError as exc:
        assert "expected a module constant" in str(exc), exc
    else:
        raise AssertionError("accepted a read of the cursor after the loop")
    # The specialized walk returns only the receiver. The statement rule
    # returns a pair and binds its second component before the next call.
    other = capture.capture_root(ir, root)
    assert other.emission["steps"]
    slot = other.evidence["symbols"][cursor["symbol"]]["slot"]
    tree = other.definitions[-1]
    result = f"G.Pair{{G.Name{{0n}}, G.Name{{{slot}n}}}}"
    bind = f"G.Let{{{slot}n, G.Second{{"
    _, bound, rest = tree.rpartition(bind)
    assert bound and result in tree
    _, call, arguments = rest.partition("G.Call{")
    assert call and f"G.Name{{{slot}n}}" in arguments
    tree = other.modules()["Capture.bend"]
    handed = r"G\.Let\{(\d+n), G\.Second\{G\.Name\{\d+n\}\}, G\.Let\{0n, G\.Share\{G\.Call\{[^()]*G\.Name\{\1\}, body\d+\(\)"
    if len(re.findall(handed, tree)) != 1:
        raise AssertionError("the call after the loop doesn't read the loop's last cursor")
    print("Only the statement rule passed the updated cursor to the next call")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    check_sources(folder)
    check_bodies(folder, record)
    high = "Z.weight(31n)"
    given = tables(ROOTS, NODES, SYMBOLS)
    cases = [(arguments(*keys), True, model(*keys)) for keys in
             [(1, 0), (0, 1), (-1, 0), (0, -1), (2, 0), (-3, 0), (0, 2), (0, 0), (2, 2)]]

    def refused(roots, nodes=NODES, symbols=SYMBOLS):
        return arguments(1, 0, (roots, nodes, symbols)), False, "S.Fault{}"

    # A root and a kind can be any 32-bit pattern, but not a larger number.
    low = [[0, MINUS, MINUS, MINUS], [0, MINUS - 7, 1 << 31, 0], [1, 7, 0, MINUS]]
    assert model(1, 0, (low, [1, 2], [])).count("4294967288n") == 2
    wide = [[0, 1 << 32, 0, MINUS]]

    check_examples(folder, cases + [
        (arguments(1, 0, (low, [1, 2], [])), True, model(1, 0, (low, [1, 2], []))),
        (arguments(1, 2, (wide, [0], [])).replace(f"{1 << 32}n", "Z.weight(32n)"), False, receiver(wide, [0], [])),
        (arguments(0, 1, ([], [], [])), True, receiver([], [], [])),
        # The destination must fit in a signed 32-bit number, also when the
        # source is empty. With another source the head table would grow.
        (f"{given},{high},2n", False, receiver(ROOTS, NODES, SYMBOLS)),
        # A list must go to earlier rows and a head must name a row.
        refused([[0, 5, 0, 1], *ROOTS[1:]]),
        refused(ROOTS, [9, 2]),
        refused(ROOTS, [3, 9]),
    ])
    reject_wasm(folder, record, [
        ("root column", "41046a410410fd17410410fd17280200ac2105", "41086a410410fd17410410fd17280200ac2105"),
        ("shared tail", "20032004510d01", "20032004520d01"),
    ], "parts")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
