"""Exercise the list search and the row append of check_add_root and reject changed bodies."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from closed_terms import ClosedBook
from trusted import wasm
from trusted.layout import Reader


MINUS = (1 << 32) - 1
# Key 0 has the list row 1, row 0. Key 1 has no list and key -1 has row 2.
ROOTS = [[0, 5, 0, MINUS], [0, 6, 1, 0], [MINUS, 7, 0, MINUS]]
NODES = [1]
SYMBOLS = [2]


def term(rows):
    head = "Nil{}"
    for row in reversed(rows):
        cells = "Nil{}"
        for x in reversed(row):
            cells = f"Con{{{x}n, {cells}}}"
        head = f"Con{{{cells}, {head}}}"
    return head


def table(rows):
    return "[" + ",".join("[" + ",".join(f"{x}n" for x in row) + "]" for row in rows) + "]"


def receiver(roots, nodes, symbols):
    tail = "S.EmptyRecord{}"
    for key, rows in ((12, [[x] for x in symbols]), (11, [[x] for x in nodes]), (10, roots)):
        tail = f"S.Field{{{key}n, S.Table{{{term(rows)}}}, {tail}}}"
    return f"S.Good{{{tail}}}"


def interpret(folder, terms, cases):
    """Evaluate answer0, answer1, ... in terms and compare each with its case.

    A case starts with its label and ends with the expected value or None.
    """
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        # Keep the inputs and callees, without the laws about the root.
        source = (case / "Target.bend").read_text()
        (case / "Target.bend").write_text(source.split("law linkage:")[0])
        (case / "Cases.bend").write_text("\n".join(terms) + "\n")
        subprocess.run(["bend", "Cases.bend", "-o", "Cases.bendtt"], check=True, cwd=case)
        book = ClosedBook((case / "Cases.bendtt").read_text())
        for i, (label, *_, answer) in enumerate(cases):
            book.fuel, book.nodes = 10_000_000, 10_000_000
            value = book.quote(book.invoke(f"answer{i}", ())).pretty()
            assert value == (answer or "S.Fault{}"), (label, value)


def tables(roots, nodes, symbols):
    return ",".join(map(table, (roots, [[x] for x in nodes], [[x] for x in symbols])))


def word(x):
    return f"{x}n" if x >= 0 else f"Nat.sub(Z.mask(64n),{-1 - x}n)"


def arguments(value, root, kind, roots=ROOTS, nodes=NODES, symbols=SYMBOLS):
    return f"{tables(roots, nodes, symbols)},{word(value)},{word(root)},{word(kind)}"


def check_bodies(folder, record):
    """Interpret changed copies of the complete body on one small receiver.

    The proof can reject a changed body only because its lemmas quote the
    original one. These cases ask the interpreter for a result instead.
    """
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
    fresh = receiver([*ROOTS, [0, 8, 0, 1]], [3], SYMBOLS)
    again = receiver([*ROOTS, [0, 5, 0, 1]], [3], SYMBOLS)
    known, new = (0, 5, 0), (0, 8, 0)
    copy = "2009411010fd172005411010fd174110fc0a0000"
    visit = "ac210c0c000b0b"
    entry = body[:8].hex()
    cases = [
        ("a known root", change(), known, kept),
        ("a new root", change(), new, fresh),
        # A changed body that stays inside the rules gets its own result.
        ("the end of the search instead of the return", change(("0c030b", "0c020b")), known, again),
        ("the root column instead of the kind", change(
            ("41086a410410fd17410410fd172802002006470d00", "41046a410410fd17410410fd172802002006470d00")), known, again),
        ("any other root instead of the root", change(("2005470d00", "2005460d00")), known, again),
        ("the root as the first cell", change(("2001a7210a", "2002a7210a")), new,
         receiver([*ROOTS, [8, 8, 0, 1]], [3], SYMBOLS)),
        ("the root as the last cell", change(("200ba721062005", "2002a721062005")), new,
         receiver([*ROOTS, [0, 8, 0, 8]], [3], SYMBOLS)),
        ("the row size as the new head", change(("20002001200c10", "20002001200b10")), new,
         receiver([*ROOTS, [0, 8, 0, 1]], [16], SYMBOLS)),
        ("no new head", change(("20002001200c10ea03", "")), new,
         receiver([*ROOTS, [0, 8, 0, 1]], NODES, SYMBOLS)),
        ("a list that never ends", change(("410c6a410410fd17410410fd17280200" + visit,
                                           "41086a410410fd17410410fd17280200" + visit)), new, None),
        ("a cursor that never moves", change((visit, "ac1a0c000b0b")), new, None),
        ("a store in the search", change((visit, "ac210c200741003602000c000b0b")), new, None),
        ("an update call in the search", change((visit, "ac210c2000200142" "0010ea030c000b0b")), new, None),
        ("a local that the search assigned", change(("200ba72106", "200da72106")), new, None),
        ("a frame without room for the row", change(("41106a2205", "410c6a2205")), new, None),
        ("cells out of order", change(("200841046a2109", "200841086a2109"), ("200841086a2105", "200841046a2105")), new, None),
        ("a missing cell", change(("2009410410fd172005360200", "")), new, None),
        ("a partial copy", change(("4110fc0a0000", "410cfc0a0000")), new, None),
        ("two copies", change((copy, copy * 2)), new, None),
        ("a copy from a released frame", change((copy, "20042400" + copy)), new, None),
        ("space for half a row", change(("4210210b", "4208210b")), new, None),
        ("no space check", change(("200b200820096bad5672", "")), new, None),
        ("a cursor that stays", change(("2008200a360200", "20082009360200")), new, None),
        ("a length that skips a row", change(("41016a2106", "41026a2106")), new, None),
        ("no new length", change(("2007200636020420074104", "20074104")), new, None),
        ("the length before the cursor", change(
            ("2008200a360200200720063602042007", "2007200636020" "42008200a3602002007")), new, None),
        ("the row in another array", change(
            ("418c016a411810fd17411810fd172107", "41a4016a411810fd17411810fd172107")), new, None),
        ("a frame kept at the end", change(("10ea030b200424000b", "10ea030b0b")), new, None),
        # Global 1 is the arena cursor. It must keep its value and cannot
        # stand for the frame in global 0. Local 14 is unused.
        ("the frame restored through global 1", change(
            (entry, "2301210e" + entry), ("10ea030b200424000b", "10ea030b200e24010b")), new, None),
        ("another row staged behind global 1", change((copy, "2301210e20042400200441106a2400" + "".join(
            "2004" + (f"41{at:02x}6a" if at else "") + "2002a7360200" for at in (0, 4, 8, 12)) + "200e2401" + copy)),
         new, receiver([*ROOTS, [8, 8, 8, 8]], [3], SYMBOLS)),
        ("a search that clears global 1", change((visit, "ac210c410024010c000b0b")), new, None),
    ]
    # A copy into the frame from a counted loop that runs once.
    loop = ("2007290300210d4280c000a7ad42004220868442208821024200210b02400340200b2002591a200441106a2400"
            "2004200da72001a74104746a4110fc0a0000200424000c010b0b")
    cases.append(("a counted loop that writes the frame", change(("4210210b", loop + "4210210b")), new, None))
    # Leave the new length to a second function while the append is open.
    # The numbers 102 and 71 are not called by the original code.
    arities = dict(target["calls"])
    assert not {102, 71} & arities.keys()
    arities |= {102: 4, 71: 3}
    start = body.index(bytes.fromhex(copy)) + len(copy) // 2
    helpers = {102: body[:start] + bytes.fromhex("2008200a3602002000200c42017c200110470b200424000b"),
               71: bytes.fromhex("2000418c016a2001a73602040b")}
    cases.append(("an append finished by another function",
                  bytes.fromhex("200020012002200310660b"), new, None))
    links = record["signature"]["lists"]
    terms = ["import Base", "import ./Wasm.bend as W", "import ./Semantics.bend as S",
             "import ./Signed.bend as Z", "import ./Target.bend as Target"]

    def quote(code, name):
        # Views allow the empty slice that bounds the counted loop.
        images = wasm.Static(set(), set(), True, set(), None)
        quoted = wasm.Body.read(Reader(code), arities.get, [], images, False).declaration(None)
        quoted = quoted.split("law encoding")[0].replace("def code()", f"def {name}()")
        return re.sub(r"\bcallee(\d+)\(\)", lambda m: f"helper{m[1]}()" if int(m[1]) in helpers
                      else f"Target.callee{m[1]}()", quoted)

    terms += [quote(helpers[i], f"helper{i}") for i in (71, 102)]
    for i, (_, code, args, _) in enumerate(cases):
        terms += [quote(code, f"code{i}"),
                  f"def answer{i}() -> S.Value:\n"
                  f"  W.run_lists(code{i}(),Target.inputs({arguments(*args)},0n,0n,0n,0n),64n,{links}n)\n"]
    # The instructions must also fit the columns. Give the unchanged body
    # a table with the same stride but other widths.
    inputs = (folder / "Target.bend").read_text().split("law linkage:")[0]
    inputs = inputs[inputs.index("def inputs("):]
    columns = "".join(f"W.Column{{{4 * i}n, {i}n, W.Dword{{}}, " for i in range(4))
    assert inputs.count(columns) == 1
    for name, wrong, args in (("an i64 and two i16 columns", ((0, "Word"), (8, "Dword"), (12, "Halfword"), (14, "Halfword")), (1, 8, 0)),
                              ("a u8 column", ((0, "Dword"), (4, "Dword"), (8, "Byte"), (12, "Dword")), known)):
        i = len(cases)
        other = "".join(f"W.Column{{{at}n, {j}n, W.{width}{{}}, " for j, (at, width) in enumerate(wrong))
        terms += [inputs.replace("def inputs(", f"def inputs{i}(").replace(columns, other),
                  f"def answer{i}() -> S.Value:\n"
                  f"  W.run_lists(Target.code(),inputs{i}({arguments(*args)},0n,0n,0n,0n),64n,{links}n)\n"]
        cases.append((name, body, args, None))
    interpret(folder, terms, cases)
    print("Interpreted", len(cases), "bodies with a list search and a row append")


def check_sources(folder):
    """Reject changed nodes of the list search and the row append."""
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    changes = []

    def change(node, *edits):
        changes.extend((node, key, wrong) for key, wrong in edits)

    loop, = (n for n in nodes.values() if n["kind"] == 28 and n["id"] in reached(nodes, root))
    limit = nodes[loop["left"]]
    row = nodes[nodes[loop["right"]]["first"]]
    test = nodes[row["next"]]
    step = nodes[test["next"]]
    both = nodes[test["left"]]
    after = nodes[loop["next"]]
    push = nodes[after["next"]]
    record = nodes[nodes[push["first"]]["next"]]
    change(loop, ("kind", 27), ("right", nodes[loop["right"]]["first"]))
    change(limit, ("integer", 41), ("left", limit["right"]))
    change(row, ("right", nodes[row["right"]]["left"]))
    # The operator must agree with its token.
    change(both, ("integer", 51), ("integer", 37))
    change(nodes[both["left"]], ("integer", 38))
    change(nodes[test["right"]], ("first", step["id"]))
    change(step, ("integer", 37), ("left", nodes[limit["left"]]["left"]))
    change(nodes[step["left"]], ("kind", 21), ("type_id", 4))
    change(nodes[nodes[step["right"]]["left"]], ("symbol", nodes[nodes[both["left"]]["left"]]["symbol"]))
    change(push, ("symbol", nodes[after["right"]]["symbol"]), ("first", record["id"]), ("third", root))
    change(record, ("type_id", 4), ("kind", 11))
    field = nodes[record["first"]]
    change(field, ("symbol", nodes[field["next"]]["symbol"]), ("next", nodes[field["next"]]["next"]))
    reject_ir(ir, root, changes)
    # The procedure rule can skip the early return or widen old.next
    # implicitly. Neither reading matches the saved source.
    reject_stale_source(folder, ir, root, original, [
        (row, "next", step["id"]), (step, "right", nodes[step["right"]]["left"])])


def reached(nodes, root):
    """Return the nodes below the body of a function, without its callees."""
    pending, seen = [root], set()
    while pending:
        node = pending.pop()
        if node in nodes and node not in seen:
            seen.add(node)
            pending += [nodes[node][k] for k in ("left", "right", "third", "first", "next")]
    return seen


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    # The search and the append nest deeper than the default limit.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    check_sources(folder)
    check_bodies(folder, record)
    # Row 1 heads the list of key 0 and row 0 ends it.
    high = "Z.weight(31n)"
    given = tables(ROOTS, NODES, SYMBOLS)
    check_examples(folder, [
        (arguments(0, 6, 1), True, receiver(ROOTS, NODES, SYMBOLS)),
        (arguments(0, 5, 0), True, receiver(ROOTS, NODES, SYMBOLS)),
        (arguments(-1, 7, 0), True, receiver(ROOTS, NODES, SYMBOLS)),
        # Equal roots of another kind and equal kinds of another root are new.
        (arguments(0, 6, 0), True, receiver([*ROOTS, [0, 6, 0, 1]], [3], SYMBOLS)),
        (arguments(0, 5, 1), True, receiver([*ROOTS, [0, 5, 1, 1]], [3], SYMBOLS)),
        (arguments(-1, 5, 0), True, receiver([*ROOTS, [MINUS, 5, 0, 2]], NODES, [3])),
        # A key without a list starts one and may enlarge its head table.
        (arguments(1, 5, 0), True, receiver([*ROOTS, [1, 5, 0, MINUS]], [1, 3], SYMBOLS)),
        (arguments(3, 5, 0), True, receiver([*ROOTS, [3, 5, 0, MINUS]], [1, MINUS, MINUS, 3], SYMBOLS)),
        (arguments(-2, -1, 0), True, receiver([*ROOTS, [MINUS - 1, MINUS, 0, MINUS]], NODES, [2, 3])),
        (arguments(0, 5, 0, [], [], []), True, receiver([[0, 5, 0, MINUS]], [0], [])),
        # Each input must fit in a signed 32-bit number.
        (f"{given},{high},5n,0n", False, "S.Fault{}"),
        (f"{given},0n,{high},0n", False, "S.Fault{}"),
        (f"{given},0n,5n,{high}", False, "S.Fault{}"),
        # A list must go to earlier rows and a head must name a row.
        (arguments(0, 8, 0, [[0, 5, 0, 1], [0, 6, 1, 0]], [1], []), False, "S.Fault{}"),
        (arguments(0, 8, 0, ROOTS, [3], SYMBOLS), False, "S.Fault{}"),
    ])
    # The staged proof starts by splitting the code, so the kernel stops
    # there. check_bodies shows what such changes do.
    reject_wasm(folder, record, [
        ("root column", "41046a410410fd17410410fd172802002005470d00", "41086a410410fd17410410fd172802002005470d00"),
        ("new length", "41016a2106", "41026a2106"),
    ], "parts")


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
