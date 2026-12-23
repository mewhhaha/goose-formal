"""Exercise the list search and the row append of check_add_root and reject changed bodies."""
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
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


def arguments(value, root, kind, roots=ROOTS, nodes=NODES, symbols=SYMBOLS):
    word = lambda x: f"{x}n" if x >= 0 else f"Nat.sub(Z.mask(64n),{-1 - x}n)"
    tables = ",".join(map(table, (roots, [[x] for x in nodes], [[x] for x in symbols])))
    return f"{tables},{word(value)},{word(root)},{word(kind)}"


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
    cases = [
        ("a known root", change(), known, kept),
        ("a new root", change(), new, fresh),
        # A changed body that stays inside the rules gets its own result.
        ("the end of the search instead of the return", change(("0c030b", "0c020b")), known, again),
        ("the root column instead of the kind", change(
            ("41086a410410fd17410410fd172802002006470d00", "41046a410410fd17410410fd172802002006470d00")), known, again),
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
    ]
    arities = dict(target["calls"])
    links = record["signature"]["lists"]
    terms = ["import Base", "import ./Wasm.bend as W", "import ./Semantics.bend as S",
             "import ./Signed.bend as Z", "import ./Target.bend as Target"]
    for i, (_, code, args, _) in enumerate(cases):
        quoted = wasm.Body.read(Reader(code), arities.get, [], None, False).declaration(None)
        quoted = quoted.split("law encoding")[0].replace("def code()", f"def code{i}()")
        terms += [re.sub(r"\bcallee(\d+)\(\)", r"Target.callee\1()", quoted),
                  f"def answer{i}() -> S.Value:\n"
                  f"  W.run_lists(code{i}(),Target.inputs({arguments(*args)},0n,0n,0n,0n),64n,{links}n)\n"]
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        # Keep the inputs and callees, without the laws about the root.
        source = (case / "Target.bend").read_text()
        (case / "Target.bend").write_text(source.split("law linkage:")[0])
        (case / "Cases.bend").write_text("\n".join(terms) + "\n")
        subprocess.run(["bend", "Cases.bend", "-o", "Cases.bendtt"], check=True, cwd=case)
        book = ClosedBook((case / "Cases.bendtt").read_text())
        for i, (label, _, _, answer) in enumerate(cases):
            value = book.quote(book.invoke(f"answer{i}", ())).pretty()
            assert value == (answer or "S.Fault{}"), (label, value)
    print("Interpreted", len(cases), "bodies with a list search and a row append")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    check_bodies(folder, record)


if __name__ == "__main__":
    import sys
    check(Path(sys.argv[1]).resolve())
