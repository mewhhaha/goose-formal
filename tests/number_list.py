"""Exercise cg_result_types, which pushes numbers to an array beside a record."""
import json
from pathlib import Path
import subprocess
import sys

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from root_append import MINUS, interpret, reached, table, term, word
from trusted import capture, wasm
from trusted.layout import Reader


ROOT = Path(__file__).resolve().parents[1]
# The element list 3, 1, 0 has the ids 9, 7, 9. Row 2 has a negative id.
LINKS = [(MINUS, 9), (0, 7), (MINUS, MINUS - 1), (1, 9)]
# A void type, a scalar, two tuples and a tuple without elements.
TYPES = [(1, -1), (4, 3), (13, 3), (13, 2), (13, -1)]
OUT = [5, 6]


def rows(links):
    """Place the next index at column 6 and the type id at column 10."""
    return [[0] * 6 + [link] + [0] * 3 + [ty] for link, ty in links]


def types(given):
    return "[" + ",".join(f"[{kind}n,0n,0n,0n,{word(first)}]" for kind, first in given) + "]"


def arguments(ident, links=LINKS, kinds=TYPES, out=OUT):
    return f"{table(rows(links))},{types(kinds)},{table([[x] for x in out])},{word(ident)}"


def result(*words, out=OUT):
    return f"S.Good{{S.Field{{0n, S.Table{{{term([[x] for x in (*out, *words)])}}}, S.EmptyRecord{{}}}}}}"


def check_bodies(folder, record):
    """Interpret changed copies of the complete body on small inputs."""
    target = record["wasm"]
    body = (folder / "Module.wasm").read_bytes()[target["instruction_offset"]:target["end_offset"]]

    def change(*edits):
        code = body
        for old, new in edits:
            old, new = bytes.fromhex(old), bytes.fromhex(new)
            assert code.count(old) == 1, (old.hex(), code.count(old))
            code = code.replace(old, new)
        return code

    def once(old, new, first=True):
        """Change one of the two equal copies of an instruction sequence."""
        old, new = bytes.fromhex(old), bytes.fromhex(new)
        assert body.count(old) == 2, (old.hex(), body.count(old))
        at = body.index(old) if first else body.rindex(old)
        return body[:at] + new + body[at + len(old):]

    top = "034020034200530d01"
    item = "41306a410410fd17410410fd17280200ac2104"
    link = "41206a410410fd17410410fd17280200ac2103"
    back = link + "0c000b0b0c010b"
    store = "2009410810fd1720043703002008200a360200"
    last = "2009410810fd1720033703002008200a360200"
    length = "200620073602042006410410fc17"
    void = "20034201520d00"
    kind = "2003420d520d00"
    # The push in the loop, from the array header to the end of the append.
    start = body.index(bytes.fromhex("2002411810fd172106"))
    end = body.index(bytes.fromhex("20091a"), start) + 3
    cases = [
        ("a tuple", change(), (2,), result(9, 7, 9)),
        ("a negative element id", change(), (3,), result((1 << 64) - 2)),
        ("a tuple without elements", change(), (4,), result()),
        ("a scalar", change(), (1,), result(1)),
        ("a void type", change(), (0,), result()),
        ("a type beyond the table", change(), (7,), result(7)),
        ("a negative type", change(), (-1,), result((1 << 64) - 1)),
        # A changed body that stays inside the rules gets its own result.
        ("the link as the element", change((item, "4120" + item[4:])), (2,), result(1, 0, (1 << 64) - 1)),
        ("the cursor as the element", change((store, store.replace("20043703", "20033703"))), (2,), result(3, 1, 0)),
        ("the kind as the element", change((last, last.replace("20033703", "20013703"))), (1,), result(1)),
        ("a list that starts one row later", change((top, "42012103" + top)), (2,), result(7, 9)),
        ("void as a scalar", change((void, void.replace("4201", "4202"))), (0,), result(0)),
        ("a tuple as a scalar", change((kind, kind.replace("420d", "420e"))), (2,), result(2)),
        ("the scalar after the elements", change((back, link + "0c000b0b0b")), (2,), result(9, 7, 9, 2)),
        ("each element twice", body[:start] + body[start:end] * 2 + body[end:], (2,), result(9, 9, 7, 7, 9, 9)),
        ("the scalar after no elements", change((back, link + "0c000b0b0b")), (4,), result(4)),
        # Every other body must have no result.
        ("a store at the header", change((store, store.replace("2009", "2006", 1))), (2,), None),
        ("a store at the capacity", change((store, store.replace("2009", "2008", 1))), (2,), None),
        ("a store at the new end", change((store, store.replace("2009", "200a", 1))), (2,), None),
        ("a store after the first word", change((store, store.replace("370300", "370308"))), (2,), None),
        ("a store of half the word", change((store, store.replace("20043703", "2004a73602"))), (2,), None),
        ("no store", change((store, "2008200a360200")), (2,), None),
        ("two stores", change((store, store[:24] + store)), (2,), None),
        ("no store of the length", change((last + length, last)), (1,), None),
        ("no store of the cursor", change((store, store[:24])), (2,), None),
        ("a longer reservation", change(("42082105", "42102105")), (2,), None),
        ("a length that grows by two", once("41016a2107", "41026a2107"), (2,), None),
        ("a length that stays", once("41016a2107", "41006a2107", False), (1,), None),
        ("a cursor that never moves", change((link, link[:-4] + "1a")), (2,), None),
        ("no test of the end", change((top, "0340")), (2,), None),
        ("a test that restarts the loop", change((top, top[:-2] + "00")), (2,), None),
        ("a cell of the previous visit", change((top, top + "20042103")), (2,), None),
        ("a push that is left open", change((store + length, store)), (2,), None),
        ("a visit that falls out of the loop", change((back, link + "0b0b0c010b")), (2,), None),
        ("the cursor after the loop", change((back, link + "0c000b0b0b"), ("20012103", "")), (2,), None),
        ("a cleared arena cursor", change((link, link + "41002400")), (2,), None),
        ("a store in the read-only record", change((link, link + "20004100360200")), (2,), None),
    ]
    arities = dict(target["calls"])
    place = record["signature"]["collected"]["parameter"]
    terms = ["import Base", "import ./Wasm.bend as W", "import ./Semantics.bend as S",
             "import ./Signed.bend as Z", "import ./Target.bend as Target"]
    for i, (_, code, args, _) in enumerate(cases):
        images = wasm.Static(set(), set(), False, set(), None)
        quoted = wasm.Body.read(Reader(code), arities.get, [], images, False).declaration(None)
        quoted = quoted.split("law encoding")[0].replace("def code()", f"def code{i}()")
        terms += [quoted.replace(" callee", " Target.callee").replace("{callee", "{Target.callee"),
                  f"def answer{i}() -> S.Value:\n"
                  f"  W.run_collect(code{i}(),Target.inputs({arguments(*args)},0n,0n,0n,0n,0n,0n,0n),64n,{place}n,"
                  f"{1 + len(LINKS)}n)\n"]
    interpret(folder, terms, cases)
    print("Interpreted", len(cases), "bodies that push numbers beside a record")


def check_sources(folder):
    """Reject changed nodes of both pushes and of the loop."""
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    inside = [nodes[i] for i in reached(nodes, nodes[root]["right"]) if i in nodes]
    changes = []

    def change(node, *edits):
        changes.extend((node, key, wrong) for key, wrong in edits)

    loop, = (n for n in inside if n["kind"] == 28)
    first, = (n for n in inside if n["next"] == loop["id"])
    push = nodes[nodes[loop["right"]]["first"]]
    move = nodes[push["next"]]
    array = nodes[push["first"]]
    item = nodes[array["next"]]
    scalar, = (n for n in inside if n["kind"] == 20 and n["symbol"] == push["symbol"] and n is not push)
    record, = (n for n in nodes.values() if n["kind"] == 4 and n["next"] in nodes and nodes[n["next"]]["next"] in nodes
               and nodes[nodes[n["next"]]["next"]]["symbol"] == array["symbol"])
    change(loop, ("kind", 27), ("left", nodes[loop["left"]]["left"]), ("right", push["id"]))
    change(nodes[loop["left"]], ("integer", 41), ("left", nodes[loop["left"]]["right"]))
    change(first, ("next", loop["next"]), ("right", loop["left"]))
    change(push, ("kind", 21), ("next", -1), ("first", item["id"]), ("third", item["id"]), ("right", item["id"]))
    change(array, ("symbol", record["symbol"]), ("next", -1), ("type_id", record["type_id"]))
    change(item, ("type_id", 1), ("left", nodes[item["left"]]["left"]), ("next", item["left"]))
    change(move, ("integer", 37), ("left", array["id"]), ("right", nodes[move["right"]]["left"]), ("next", scalar["id"]))
    change(scalar, ("first", nodes[scalar["first"]]["next"]))
    reject_ir(ir, root, changes)


def fixture(goosew):
    """Compare capture and model on small functions, and refuse the shapes around them."""
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    source = Path(__file__).with_suffix(".goose")
    nodes = f"[[8n,{MINUS}n],[{MINUS}n,0n]]"
    cases = {
        "all_rows": [(f"{nodes},[[5n]],{word(1)}", result(1, 0, out=[5])),
                     (f"{nodes},[],{word(-1)}", result(out=[])),
                     (f"{nodes},[],2n", "S.Fault{}"),
                     ("[[8n,0n]],[],0n", "S.Fault{}")],  # cycle
        "first_again": [(f"{nodes},[[5n]],1n", result((1 << 64) - 1, 5, out=[5])),
                        (f"{nodes},[],0n", result(8, 8, out=[]))],
        "read_only": [(f"{nodes},[[5n]],1n", result((1 << 64) - 1, out=[5])),
                      (f"{nodes},[],2n", "S.Fault{}")],
    }
    for name, rows_of in cases.items():
        out = subprocess.check_output([ROOT / "gooxedo", "goals", "--library", source, name],
                                      text=True, stderr=subprocess.DEVNULL)
        check_examples(Path(out.splitlines()[-1]), [(args, True, answer) for args, answer in rows_of], model=True)
    ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source]))
    names = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {names[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    refused = ("after_move", "nested", "two_arrays")
    for name in refused:
        try:
            capture.capture_root(ir, roots[name])
        except ValueError as exc:
            print("Refused", name, "with", exc)
        else:
            raise AssertionError(f"captured {name}")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))
    check_sources(folder)
    check_bodies(folder, record)
    loose = [(2, 9), (0, 7), (1, 8)]
    check_examples(folder, [
        (arguments(ident), True, result(*words)) for ident, words in
        [(2, (9, 7, 9)), (3, ((1 << 64) - 2,)), (4, ()), (1, (1,)), (0, ()), (7, (7,)), (-1, ((1 << 64) - 1,))]
    ] + [
        (arguments(2, out=[]), True, result(9, 7, 9, out=[])),
        (arguments(0, [], [], []), True, result(0, out=[])),
        # A tuple needs a list that ends and stays inside the nodes.
        (arguments(2, loose, [*TYPES[:2], (13, 2)]), False, "S.Fault{}"),
        (arguments(3, LINKS, [*TYPES[:3], (13, 4)]), False, "S.Fault{}"),
        # The first element of another type does not matter.
        (arguments(1, loose, [(1, -1), (4, 9)]), True, result(1)),
    ])
    reject_wasm(folder, record, [
        ("element column", "41306a410410fd17410410fd17280200ac2104", "41206a410410fd17410410fd17280200ac2104"),
    ], "taken", isolated=True)
    reject_wasm(folder, record, [("void kind", "20034201520d00", "20034202520d00")], "compiled", isolated=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
