"""Exercise the row numbers that node_extra_index keeps in two arrays, and reject changed versions."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows
from closed_terms import ClosedBook
from trusted import bend, kernel, reference, wasm
from trusted.capture import capture_root
from trusted.layout import Reader

TESTS = Path(__file__).resolve().parent
MINUS = (1 << 32) - 1


def source(folder):
    """Every change to a statement is refused or gives another meaning."""
    ir, root, body = checked_rows(folder)
    nodes, tokens = ir["nodes"], ir["tokens"]
    tree = body.modules()["Capture.bend"]

    def below(i):
        while i in nodes:
            yield nodes[i]
            for k in ("left", "right", "third", "first"):
                yield from below(nodes[i][k])
            i = nodes[i]["next"]

    # Type names have no tokens. An implicit `len` has a token of its own node.
    own = [n for n in below(nodes[root]["right"]) if n["kind"] not in (38, 39) and n["token"] in tokens]
    names = sorted({n["symbol"] for n in own if n["kind"] == 17 and n["type_id"] == 5})
    refused = distinct = 0

    def another(*changes):
        nonlocal refused, distinct
        prior = [row[key] for row, key, _ in changes]
        for row, key, value in changes:
            row[key] = value
        try:
            assert capture_root(ir, root).modules()["Capture.bend"] != tree, [(r["id"], k, v) for r, k, v in changes]
            distinct += 1
        except ValueError:
            refused += 1
        for (row, key, _), value in zip(changes, prior):
            row[key] = value

    for n in own:
        if n["kind"] == 17 and n["type_id"] == -1:
            continue
        another((n, "kind", n["kind"] + 1))
        if n["next"] >= 0:
            another((n, "next", nodes[n["next"]]["next"]))
        if n["third"] >= 0:
            another((n, "third", -1))
        if n["left"] >= 0 and n["right"] >= 0:
            another((n, "left", n["right"]), (n, "right", n["left"]))
        if n["kind"] == 12:
            another((n, "integer", n["integer"] + 1), (tokens[n["token"]], "text", str(n["integer"] + 1)))
        if n["kind"] == 17 and n["type_id"] == 5:
            for name in names:
                if name != n["symbol"]:
                    another((n, "symbol", name))
    assert distinct and refused > distinct
    assert capture_root(ir, root).modules()["Capture.bend"] == tree
    print("Rejected", refused, "and distinguished", distinct, "changes to checked IR")


def signature(folder, receipt):
    """The kernel derives the roles of the tables again from the archived rows."""
    raw = (folder / "capture.json").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()

    def audit(change=None):
        cap, sig = json.loads(raw), json.loads(json.dumps(receipt["signature"]))
        if change:
            change(cap["functions"][0], sig, cap)
        kernel.audit_inputs(proof, sig, cap, receipt["function"], json.loads(json.dumps(receipt["wasm"])))

    def role(**changes):
        def change(function, sig, _):
            for record in (function, sig):
                record["placed"] = {**record["placed"], **changes}
        return change

    def table(function, name):
        entry, = (f["table"] for f in function["projected"]["observed"] if f["name"] == name)
        return entry

    capture = json.loads(raw)
    texts = {t["id"]: t["text"] for t in capture["tokens"]}
    nodes = {n["id"]: n for n in capture["nodes"]}
    record = capture["functions"][0]["projected"]
    names = {f["name"]: record["fields"][f["ordinal"]] for f in record["observed"]}

    def call(name, array):
        found = [n for n in nodes.values() if n["kind"] == 20 and texts[n["token"]] == name
                 and nodes[n["first"]]["symbol"] == names[array]]
        return found[0]

    def rename(node, text):
        """Change the text of one node in the archived rows."""
        def change(f, s, c):
            token = max(t["id"] for t in c["tokens"]) + 1
            old, = (t for t in c["tokens"] if t["id"] == node["token"])
            c["tokens"].append({**old, "id": token, "text": text})
            row, = (n for n in c["nodes"] if n["id"] == node["id"])
            row["token"] = token
        return change

    def edit(node, **fields):
        def change(f, s, c):
            row, = (n for n in c["nodes"] if n["id"] == node["id"])
            row.update(fields)
        return change

    pushed, appended = call("push", "node_extra_slots"), call("append", "node_extra_direct")
    zero, view = nodes[nodes[pushed["first"]]["next"]], nodes[nodes[appended["first"]]["next"]]
    zeros = nodes[view["left"]]
    decl, = (n for n in nodes.values() if n["kind"] == 10 and n["symbol"] == zeros["symbol"])
    item = nodes[nodes[decl["right"]]["first"]]
    store = next(n for n in nodes.values() if n["kind"] == 36 and nodes[n["left"]]["kind"] == 22)
    visit = next(n for n in nodes.values() if n["kind"] == 29 and nodes[n["left"]]["symbol"] == names["node_extras"])
    row_push = call("push", "node_extras")

    def grow(*parts):
        """Add nodes to the archive: copies of others, where an integer names an earlier part."""
        def change(f, s, c):
            first = max(nodes) + 1
            for i, (old, fields) in enumerate(parts):
                links = {k: first + v[0] if isinstance(v, tuple) else v for k, v in fields.items()}
                c["nodes"].append({**old, "id": first + i, "next": -1, **links})
        return change

    index = nodes[store["left"]]
    ref = nodes[index["left"]]
    header = nodes[ref["left"]] if ref["kind"] == 18 else ref
    types = {t["id"]: t for t in capture["components"]}

    def header_of(array):
        return header, {"symbol": names[array], "type_id": nodes[names[array]]["type_id"]}

    def row_store(array):
        """Assign a column of an existing row."""
        array_type = types[nodes[names[array]]["type_id"]]["element"]
        kind = types[types[array_type]["element"]]
        return grow(header_of(array), (ref, {"kind": 18, "integer": 23, "left": (0,), "type_id": array_type}),
                    (index, {"left": (1,), "type_id": kind["id"]}),
                    (header, {"left": (2,), "symbol": kind["first"], "type_id": nodes[kind["first"]]["type_id"]}),
                    (store, {"left": (3,)}))

    def method(name, array):
        def change(f, s, c):
            grow(header_of(array), (row_push, {"first": (0,)}))(f, s, c)
            rename({"id": max(n["id"] for n in c["nodes"]), "token": row_push["token"]}, name)(f, s, c)
        return change

    def query_push(f, s, c):
        """A callee of the visit appends a row."""
        body = nodes[nodes[c["functions"][1]["root"]]["right"]]
        edit(body, first=row_push["id"])(f, s, c)

    audit()
    # Each change leaves the evidence as it is. Only the archived rows tell.
    rows = [
        ("a push of one", edit(zero, integer=1)), ("another text of zero", rename(zero, "1")),
        ("a wide zero", edit(zero, type_id=5)), ("two pushed values", edit(zero, next=view["id"])),
        ("a pop of the slots", rename(pushed, "pop")), ("a clear of the direct index", rename(appended, "clear")),
        ("an append of something else", edit(view, kind=17)), ("a slice with a start", edit(view, right=zero["id"])),
        ("an array of ones", edit(item, integer=1)), ("an array without a fill", edit(nodes[decl["right"]], kind=17)),
        ("a compound store", rename(store, "+=")), ("a store of a wide number", edit(nodes[store["right"]], type_id=5)),
        ("a row number of another type", edit(nodes[nodes[visit["first"]]["next"]], type_id=4)),
        ("a push during the visit", edit(nodes[visit["right"]], first=row_push["id"])),
        ("a store to a row of nodes", row_store("nodes")), ("a store to an existing new row", row_store("node_extras")),
        *((f"{m} of {a}", method(m, a)) for a in ("nodes", "node_extras") for m in ("pop", "clear", "resize", "append", "push")),
        *((f"another {a}", grow(header_of(a), (store, {"left": (0,)})))
          for a in ("nodes", "node_extras", "node_extra_slots", "node_extra_direct")),
        ("an address of an element", grow((ref, {"kind": 18, "integer": 49, "left": index["id"]}))),
        ("a store through a pointer", grow((ref, {"kind": 18, "integer": 23, "left": zeros["id"]}), (store, {"left": (0,)}))),
        ("a slice of the slots", grow(header_of("node_extra_slots"), (view, {"left": (0,)}))),
        ("a query that adds a row", query_push),
    ]
    changes = rows + [
        ("no roles", lambda f, s, c: (f.pop("placed"), s.pop("placed"))),
        ("roles missing from the receipt", lambda f, s, c: s.pop("placed")),
        ("roles missing from the capture", lambda f, s, c: f.pop("placed")),
        ("exchanged tables", role(rows=6, arrays=[7, 8])), ("another table of rows", role(rows=4)),
        ("one array", role(arrays=[6])), ("no array", role(arrays=[])), ("arrays out of order", role(arrays=[7, 6])),
        ("an array twice", role(arrays=[6, 7, 7])), ("rows as an array", role(arrays=[6, 7, 8])),
        ("Boolean rows", role(rows=True)), ("another counter", role(scalars=[4])), ("no counter", role(scalars=[])),
        ("no new rows", role(literals=[])), ("an unknown role", role(spare=1)),
        ("an array that never grows", lambda f, s, c: table(f, "node_extra_direct").pop("grow")),
        ("written nodes", lambda f, s, c: table(f, "nodes").update(append=True)),
        ("rows without a push", lambda f, s, c: table(f, "node_extras").pop("append")),
        ("wrong stride", lambda f, s, c: table(f, "node_extras").update(stride=36)),
        ("two results", lambda f, s, c: f.update(results=[5, 5])), ("no result", lambda f, s, c: f.update(results=[])),
        ("a rebuild", lambda f, s, c: f.update(rebuild={})),
        ("roles in a callee", lambda f, s, c: c["functions"][1].update(placed=f["placed"])),
        ("a callee without a result", lambda f, s, c: c["functions"][1].update(results=[])),
    ]
    for label, change in changes:
        try:
            audit(change)
        except (KeyError, ValueError, IndexError):
            pass
        else:
            raise AssertionError(f"accepted {label}")
    print("Rejected", len(changes), "changes to the index arrays")
    copies(proof)


def copies(proof):
    """The fingerprint leaves out template copies of the proof, unless a statement names one."""
    book = reference.declarations(proof)
    kept = reference.separate(book, "wasm")
    extra = sorted(book.keys() - kept.keys())
    pinned = reference.closure(kept, "wasm")
    assert extra and all(reference.INSTANCE.search(name) for name in extra)
    # A reached copy or any other definition of the interpreter still counts.
    reached = next(name for name in kept if name.startswith("Wasm_3a_dispatch.q"))
    for name in (reached, "Wasm_3a_run__placed", "Wasm_3a_note__loop"):
        changed = {**book, name: book[name] + " "}
        assert reference.closure(reference.separate(changed, "wasm"), "wasm") != pinned, name
    changed = {**book, extra[0]: book[extra[0]] + " ", "Wasm_3a_spare": "Wasm_3a_spare : Nat =\n  (.Zero, ())"}
    assert reference.closure(reference.separate({**book, extra[0]: book[extra[0]] + " "}, "wasm"), "wasm") == pinned
    assert reference.closure(reference.separate(changed, "wasm"), "wasm") != pinned
    for name in ("certified", "Target_3a_execution", "LAWS_3a_node__extra__index"):
        head, _, body = book[name].partition("\n")
        try:
            reference.separate({**book, name: f"{head.removesuffix('=')}{extra[0]} =\n{body}"}, "wasm")
        except ValueError:
            continue
        raise AssertionError(f"{name} may name a copy that nothing pins")
    # The same through a helper of the law.
    law, helper = "LAWS_3a_node__extra__reuse", "NodeExtras_3a_record"
    changed = {**book, "Extra_3a_helper": f"Extra_3a_helper : Nat =\n  {extra[0]}",
               law: book[law].replace(helper, "Extra_3a_helper", 1)}
    assert changed[law] != book[law]
    try:
        reference.separate(changed, "wasm")
    except ValueError:
        pass
    else:
        raise AssertionError("a helper hides a copy that nothing pins")
    print("Rejected 8 changes to the pinned interpreter")


SMALL = """struct Extra { node: i32 = -1, spare: i32 = -1 }
struct State { slots: i32[>..]&, extras: Extra[>..]&, count: i64 }
"""
REUSE = "if id < s.slots.len { let entry = s.slots[id]; if entry != 0 { return entry - 1; } }"
FILL = """else {
  let size = id + 1;
  var zeros: i32[8] = [0; 8];
  while s.slots.len < size {
    var chunk = size - s.slots.len;
    if chunk > 8 { chunk = 8; }
    s.slots.append(zeros[..chunk]);
  }
}"""
PUSH = """let index = s.extras.len;
s.slots[id] = (index + 1) as i32;
s.extras.push(Extra { node: id as i32 });
return index;"""
ALL = f"{REUSE} {FILL} {PUSH}"
SHAPES = [
    (ALL, True),
    # The order of the store and the push, the offset and the number of the row are part of the meaning.
    (ALL.replace("(index + 1)", "index"), True), (ALL.replace("return entry - 1", "return entry"), True),
    (ALL.replace("return index;", "return index + 1;"), True), (ALL.replace("id + 1;", "id + 2;"), True),
    (ALL.replace("node: id as i32", "node: -1"), True),
    (ALL.replace("s.slots[id] = (index + 1) as i32;", "").replace("return index;",
                 "s.slots[id] = (index + 1) as i32; return index;"), True),
    # Pushing one zero at a time is the other loop that fills an array. It means the same.
    (f"{REUSE} else {{ let size = id + 1; while s.slots.len < size {{ s.slots.push(0); }} }} {PUSH}", True),
    # A loop has to append zeros, all of them from its own array and never past the bound.
    (ALL.replace("[0; 8]", "[1; 8]"), False), (ALL.replace("chunk > 8 { chunk = 8; }", "chunk > 8 { chunk = 7; }"), False),
    (ALL.replace("chunk > 8", "chunk > 9"), False), (ALL.replace("if chunk > 8 { chunk = 8; }", ""), False),
    (ALL.replace("size - s.slots.len", "size + 1 - s.slots.len"), False),
    (ALL.replace("while s.slots.len < size", "while s.slots.len <= size"), False),
    (ALL.replace("zeros[..chunk]", "zeros[..]"), False), (ALL.replace("  while s", "  zeros[0] = 1;\n  while s"), False),
    (ALL.replace("append(zeros[..chunk]);", "append(zeros[..chunk]); s.count += 1;"), False),
    (f"{REUSE} else {{ let size = id + 1; while s.slots.len < size {{ s.slots.push(1); }} }} {PUSH}", False),
    # Several rows can be new.
    (ALL.replace("let index = s", "s.extras.push(Extra { node: 0 }); let index = s"), True),
    # A row has to come from a constructor, and every path returns one number.
    (ALL.replace("Extra { node: id as i32 }", "s.extras[0]"), False),
]


def shapes():
    """Capture only the loops whose meaning the interpreter states, and keep other bodies apart."""
    models = set()
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "shapes.goose"
        for body, legal in SHAPES:
            path.write_text(f"{SMALL}fn place(s: State&, id: i64) -> i64 {{ {body} }}\n")
            run = subprocess.run([TESTS.parent / "gooxedo", "model", "--library", path, "place"],
                                 capture_output=True, text=True)
            if (run.returncode == 0) != legal or "Traceback" in run.stderr or "goosew failed" in run.stderr:
                raise AssertionError(f"{body}: {run.stdout[-300:]}{run.stderr[-600:]}")
            if legal:
                models.add(run.stdout)
    legal = sum(legal for _, legal in SHAPES)
    assert len(models) == legal - 1
    print("Rejected", len(SHAPES) - legal, "unsupported bodies and distinguished", len(models))


def fresh(node):
    return [node % 2**32, *[MINUS] * 5, 2**64 - 1]


def home(key, size):
    code = key % 2**64 * 11400714819323198485 % 2**64
    return (code ^ code >> 32) & size - 1


def slot(slots, extras, key):
    at = home(key, len(slots))
    while slots[at] and extras[slots[at] - 1][0] != key % 2**32:
        at = (at + 1) % len(slots)
    return at


def index(slots, direct, extras, count, key):
    """The source function for a record without nodes."""
    slots, direct = list(slots), list(direct)
    row = len(extras)
    if key >= 0:
        if key < len(direct) and direct[key]:
            return direct[key] - 1, slots, direct, extras, count
        if key >= len(direct):
            direct += [0] * (max(key + 1, 2 * len(direct), 64) - len(direct))
        direct[key] = row + 1
        return row, slots, direct, [*extras, fresh(key)], count
    if slots and (entry := slots[slot(slots, extras, key)]):
        return entry - 1, slots, direct, extras, count
    if 2 * count >= len(slots):
        slots = [0] * (2 * len(slots) or 32)
        for i, (node, *_) in enumerate(extras):
            if node >> 31:
                slots[slot(slots, extras, node - 2**32)] = i + 1
    slots[slot(slots, extras, key)] = row + 1
    return row, slots, direct, [*extras, fresh(key)], count + 1


def small(x, width):
    """A natural number for a Bend term. Bend writes a large one in unary."""
    x %= 2**width
    return f"{x}n" if x < 2**16 else f"Nat.sub(Z.mask({width}n),{2**width - 1 - x}n)"


def arguments(slots, direct, extras, count, key):
    column = lambda xs: "[" + ",".join(f"[{x}n]" for x in xs) + "]"
    rows = "[" + ",".join("[" + ",".join([*(small(x, 32) for x in r[:6]), small(r[6], 64)]) + "]" for r in extras) + "]"
    return f"[],{column(slots)},{column(direct)},{rows},{count}n,{small(key, 64)}"


def result(row, slots, direct, extras, count):
    def term(rows):
        text = "Nil{}"
        for cells in reversed(rows):
            inner = "Nil{}"
            for x in reversed(cells):
                inner = f"Con{{{x}n, {inner}}}"
            text = f"Con{{{inner}, {text}}}"
        return f"S.Table{{{text}}}"

    record = "S.EmptyRecord{}"
    for key, value in ((9, f"S.Word{{{count}n}}"), (8, term(extras)), (7, term([[x] for x in direct])),
                       (6, term([[x] for x in slots])), (4, term([]))):
        record = f"S.Field{{{key}n, {value}, {record}}}"
    return f"S.Good{{S.Pair{{S.Word{{{row}n}}, {record}}}}}"


def quoted(folder, target, cases):
    """Bend declarations body0(), body1() and so on for changed copies of the body."""
    body = (folder / "Module.wasm").read_bytes()[target["instruction_offset"]:target["end_offset"]]
    arities = dict(target["calls"])
    for i, edits in enumerate(cases):
        code = body
        for before, after in edits:
            before, after = bytes.fromhex(before), bytes.fromhex(after)
            assert code.count(before) == 1, (before.hex(), code.count(before))
            code = code.replace(before, after)
        text = wasm.Body.read(Reader(code), arities.get, [], None, False).declaration(None)
        # Leave out the laws about the bytes.
        text = "\n".join(part for part in re.split(r"\n(?=def |law )", text)
                         if part.splitlines()[0].endswith("-> W.Code:"))
        text = re.sub(r"\bcode(\w*)\(", rf"body{i}\1(", text)
        yield re.sub(r"\bcallee(\d+)\(\)", r"Target.callee\1()", text)


# Each state reaches one path of the body. Row 0 names -3 and row 1 names 1.
ROWS = [fresh(-3), fresh(1)]
SLOTS = [0] * 4
SLOTS[home(-3, 4)] = 1
FULL = [0] * 2
FULL[home(-3, 2)] = 1
KNOWN = SLOTS, [0, 2], ROWS, 1, 1
FREE = SLOTS, [0, 2], ROWS, 1, 0
LONGER = SLOTS, [0, 2], ROWS, 1, 2
FOUND = SLOTS, [0, 2], ROWS, 1, -3
HASHED = SLOTS, [0, 2], ROWS, 1, -9
DOUBLED = FULL, [0, 2], ROWS, 1, -9
FIRST = [], [], [], 0, -9
STATES = KNOWN, FREE, LONGER, FOUND, HASHED, DOUBLED, FIRST
# An entry without a row, no empty slot and a slot without a row.
REFUSED = (SLOTS, [0, 4], ROWS, 1, 1), ([1, 1], [0, 2], ROWS, 0, -9), ([0, 0, 0, 9], [0, 2], ROWS, 1, -9)


def interpreted(folder, target, cases, fuel=30_000_000):
    """Evaluate every changed body on its state, and yield the answer of the interpreter.

    The entry condition of every state comes first.
    """
    terms = ["import Base", "import ./Wasm.bend as W", "import ./Semantics.bend as S", "import ./Signed.bend as Z",
             "import ./Target.bend as Target", "import ./Requires.bend as R", "import ./Capture.bend as C",
             "import ./Goose.bend as G", *quoted(folder, target, [edits for _, edits, _ in cases])]
    for i, state in enumerate((*STATES, *REFUSED)):
        terms.append(f"def allowed{i}() -> S.Value:\n"
                     f"  G.eval(R.entry(),C.inputs({arguments(*state)}),S.Exact{{}})\n")
    for i, (_, _, state) in enumerate(cases):
        terms.append(f"def answer{i}() -> S.Value:\n"
                     f"  W.run_placed(body{i}(),Target.inputs({arguments(*state)},{','.join(['0n'] * 9)}),64n)\n")
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        path = case / "Target.bend"
        path.write_text(path.read_text().split("law linkage:")[0])
        (case / "Cases.bend").write_text("\n".join(terms) + "\n")
        env = dict(os.environ)
        subprocess.run([*bend.command("bend", case, env), "Cases.bend", "-o", "Cases.bendtt"], check=True, cwd=case, env=env)
        text = (case / "Cases.bendtt").read_text()
    sys.setrecursionlimit(100000)
    names = [f"allowed{i}" for i in range(len(STATES) + len(REFUSED))] + [f"answer{i}" for i in range(len(cases))]
    for name in names:
        # The reduction limit applies to each case.
        book = ClosedBook(text)
        book.fuel = book.nodes = fuel
        yield book.quote(book.invoke(name, ())).pretty()


def replaced(rows, row, cells):
    return [*rows[:row], cells, *rows[row + 1:]]


def expected():
    """Changed bodies, a state for each, and the answer that the changed code gives.

    A changed body may give a wrong answer on an admitted state. Then its
    statement is false, and no proof of it can exist. A fault says the same.
    """
    _, slots, direct, extras, count = index(*FREE)
    _, hashed, old, more, counted = index(*HASHED)
    grown = index(*DOUBLED)[1]
    wrong = lambda values, at, by: replaced(values, at, values[at] + by)
    place = slot(hashed, more, -9)
    yield "a direct entry without its offset", [("200642017ca72112", "200642007ca72112")], FREE, \
        (2, slots, wrong(direct, 0, -1), extras, count)
    yield "a direct entry with a second offset", [("200642017ca72112", "200642027ca72112")], FREE, \
        (2, slots, wrong(direct, 0, 1), extras, count)
    yield "a slot without its offset", [("200342017ca72111", "200342007ca72111")], HASHED, \
        (2, wrong(hashed, place, -1), old, more, counted)
    yield "a slot with a second offset", [("200342017ca72111", "200342027ca72111")], HASHED, \
        (2, wrong(hashed, place, 1), old, more, counted)
    yield "a rebuilt slot without its offset", [("200842017ca72113", "200842007ca72113")], DOUBLED, \
        (2, wrong(grown, slot(grown, more, -3), -1), old, more, counted)
    yield "a count that stays", [("42017c21042010410810fd17", "42007c21042010410810fd17")], HASHED, \
        (2, hashed, old, more, counted - 1)
    for name, state, before in (("direct entry", KNOWN, "201241016bac21020c04"), ("slot", FOUND, "201041016bac21020c02")):
        row, *rest = index(*state)
        yield f"a known {name} without its offset", [(before, before.replace("41016b", "41006b"))], state, (row + 1, *rest)
    yield "a node that names another id", [("2001a721132012", "2003a721132012")], HASHED, \
        (2, hashed, old, [*ROWS, fresh(2)], counted)
    # The chunk holds 62 zeros here. The copy would read what the fill left out.
    yield "a partial fill", [("4100418020fc0b00", "4100418001fc0b00")], LONGER, None
    yield "no fill", [("4100418020fc0b00", "1a")], LONGER, None
    # The loop that clears the rest of the chunk is judged without running it.
    for name, local in (("a pointer", "12"), ("another number", "02"), ("the bound of the first loop", "0c")):
        yield f"a clearing loop up to {name}", [("201620144f", f"2016{'20' + local}4f")], LONGER, None
    yield "a copy of half a chunk", [("2007a72013410274fc0a0000", "2007a72013410174fc0a0000")], LONGER, None
    yield "a partial row", [("4120fc0a000020132015360200", "411cfc0a000020132015360200")], HASHED, None


def check_bodies(folder, target):
    cases = [(f"state {i}", [], state) for i, state in enumerate(STATES)]
    answers = [result(*index(*state)) for state in STATES]
    for name, edits, state, answer in expected():
        cases.append((name, edits, state))
        answers.append(result(*answer) if answer else None)
    results = interpreted(folder, target, cases)
    for allowed in [True] * len(STATES) + [False] * len(REFUSED):
        got = next(results)
        assert got == f"S.Good{{S.Bit{{{allowed}{{}}}}}}", got
    print("The entry condition admits", len(STATES), "states and refuses", len(REFUSED))
    for (name, edits, state), answer, got in zip(cases, answers, results):
        if edits:
            assert got != result(*index(*state)), f"{name}: the change makes no difference"
        assert got == answer if answer else got.startswith("S.Fault"), (name, got, answer)
        print(f"Interpreted {name}: {'a fault' if answer is None else 'a wrong answer' if edits else 'correct'}", flush=True)


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    source(folder)
    signature(folder, receipt)
    shapes()
    check_bodies(folder, receipt["wasm"])
    subprocess.run(["node", TESTS / "node_extras.mjs", folder], check=True)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    check(path if path.is_dir() else path.parent)
