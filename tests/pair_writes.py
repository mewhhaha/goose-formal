"""Check stores to two arrays of one record, each through its own header."""
from concurrent.futures import ThreadPoolExecutor
import copy
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from trusted import capture, kernel

ROOT = Path(__file__).resolve().parent.parent
CHANGES = {
    "mark": [("write the summary bit to the words", "100f41186a22", "100f41006a22"),
             ("store the summary mask in the word", "20028421052004", "20038421052004"),
             ("clear instead of set", "2002842105", "2002832105")],
    "erase": [("write the summary bit to the words", "100f41186a22", "100f41006a22"),
              ("clear the summary early", "4200520d00", "4200510d00"),
              ("set instead of clear", "2002427f85832105", "2002427f85842105")],
    "release": [("borrow the key of another row", "2001a741096c", "2002a741096c"),
                ("read another column of the key", "41086a2d0000", "41046a2d0000"),
                ("clear the summary early", "4200520d00", "4200510d00"),
                ("leave the last index unchanged", "2106200221072006", "2106200121072006")],
    "set_live": [("write the flag to the next column", "41086a2107", "41096a2107"),
                 ("return when the flag differs", "2006470d00", "2006460d00"),
                 ("advance the clock twice", "42017c2109", "42027c2109")],
    "set_cell": [("mask the wrong index in the summary", "42012006423f83868421082003", "42012001423f83868421082003"),
                 ("shift the first mask by half a word", "2001423f83862107", "2001421f83862107"),
                 ("take the word from a wider shift", "2001420687", "2001420787")],
    "hold": [("read the other table of the embedded record", "590d002000100d41046a", "590d002000100d41006a"),
             ("use only negative slots", "2105024020054200530d00", "2105024020054200590d00"),
             ("store the symbol over an address", "41206a2104", "41046a2104"),
             ("set instead of clear", "2006427f85832105", "2006427f85842105")],
    "set_contents": [("count a local change twice", "41046a2203100d29030042017c", "41046a2203100d29030042027c"),
                     ("count in the frame of island 0", "2903004200570d00", "2903004200530d00"),
                     ("add to the next column", "6c6a100d41046a", "6c6a100d41006a")],
    "mark_cell": [("test another column of the row", "410c6a2d00000d", "410b6a2d00000d"),
                  ("push to another array", "41306a2102", "41006a2102"),
                  ("count two elements", "200441016a2105", "200441026a2105"),
                  ("store past the free row", "20044102746a2104", "20044103746a2104"),
                  ("list the length", "200336020020022005", "200536020020022005"),
                  ("lose the new length", "2002200536020402", "2002200536020002"),
                  ("leave the flag clear", "2102410121032002100e", "2102410021032002100e")],
    "mark_root": [("test another flag", "41027141ff0171", "41017141ff0171"),
                  ("set another flag", "41027241ff0171", "41017241ff0171"),
                  ("replace the flags", "41027241ff0171", "41027141ff0171"),
                  ("list the length", "200336020020022005", "200536020020022005")],
    "life_mark_dirty_gcell": [("test another column of the row", "41266a410110fd17410110fd172d000045", "41256a410110fd17410110fd172d000045"),
                              ("push to another array", "4198216a", "41b0216a"),
                              ("reserve no bytes", "42042108", "42002108"),
                              ("count two elements", "41016a2104", "41026a2104"),
                              ("list the length", "200336020020052007", "200436020020052007"),
                              ("leave the arena cursor", "20052007360200", "20052006360200"),
                              ("store the length before the cursor", "2005200736020020022004360204", "2002200436020420052007360200"),
                              ("lose the new length", "20022004360204", "20022004360200"),
                              ("leave the flag clear", "41012103", "41002103")],
    "life_mark_dirty_groot": [("list a root of class frame 0", "2802004100480541", "28020041004c0541"),
                              ("test another flag", "41027141ff0171", "41017141ff0171"),
                              ("set another flag", "41027241ff0171", "41017241ff0171"),
                              ("replace the flags", "41027241ff0171", "41027141ff0171"),
                              ("leave the arena cursor", "20052007360200", "20052006360200")],
    "reserve": [("skip the words growth one word early", "2001550d01", "2001590d01"),
                ("skip the groups growth one word early", "590d01", "550d01"),
                ("clear instead of set", "200284210a", "200283210a")],
}
# The name of a row is a snapshot in both models while nothing in the function can write
# the row, directly or through a call.
WRITES = "m.words[cell] = 0; m.last = 2;"
HELD = "let key: const Key& = m.keys[cell]; "
HELPERS = """
struct Link { a: i32, b: i32, next: i32 }
root struct Lists { links: Link[>..], heads: i32[>..], big: i64[>..] }
fn reset(m: Marks&, cell: i64) { m.keys[cell].root = 3; }
fn seta(m: Lists&, h: i64) { m.links[h].a = 3; }
fn grow(m: Marks&, cell: i64) { while m.words.len <= cell { m.words.push(0); } m.words[cell] = 0; m.last = 2; }
"""
REJECTED = {
    "grown": (HELD + "m.keys.push(Key { 1, 2, false }); if key.global { m.last = cell; }", "invalid table link"),
    # A growth loop must be nothing but zero pushes to the same record.
    "filled": ("while m.words.len <= cell { m.words.push(1); } " + WRITES, "expected a zero push"),
    "counted": ("while m.last < cell { m.last += 1; } " + WRITES, "expected two list search steps"),
    "mixed": ("while m.words.len <= cell { m.words.push(0); m.last = 1; } " + WRITES, "expected an i64 cursor"),
    "twofold": ("while cell < 9 && m.words.len <= cell { m.words.push(0); } " + WRITES, "expected one comparison in a growth guard"),
    "straight": ("m.words.push(0); m.words.push(1); m.last = 2;", "expected one push to each array"),
    "hidden": ("grow(m, cell); " + WRITES, "a growth loop needs the entry condition of the checked function"),
}
# Here the row can change while its name is in use, so each read goes to the table again.
LIVE = {
    "stale": HELD + "m.keys[cell].root = 3; if key.global { m.last = cell; }",
    "called": HELD + "reset(m, cell); if key.global { m.last = cell; }",
    "inner": "if cell > 0 { " + HELD + "m.keys[cell].root = 3; if key.global { m.last = cell; } }",
    "earlier": "if cell > 0 { m.keys[cell].root = 3; " + HELD + "if key.global { m.last = cell; } }",
    "beside": "if cell > 0 { " + HELD + "if key.global { m.last = cell; } } else { m.keys[cell].root = 3; }",
    "nested": "if cell > 0 { " + HELD + "reset(m, cell); if key.global { m.last = cell; } }",
}
# A list search and a push leave existing rows alone. A store does not.
SEARCH = """var at: i64 = m.heads[h] as i64;
    while at >= 0 { let r: const Link& = m.links[at]; if r.a == a && r.b == b { return; } at = r.next as i64; }
"""
LINK = "let k: const Link& = m.links[h]; "
GROWN = " m.links.push(Link { a: a, b: b, next: a }); m.heads.resize(h, -1); m.heads[h] = "
LISTS = {
    "direct": SEARCH + LINK + "m.links[h].a = 3;" + GROWN + "k.a;",
    "callee": SEARCH + LINK + "seta(m, h);" + GROWN + "k.a;",
    "before": LINK + "seta(m, h); " + SEARCH + GROWN + "k.a;",
    "branch": SEARCH + "if h > 0 { " + LINK + "m.links[h].a = 3; m.heads[h] = k.a; }" + GROWN + "a;",
    "fixed": SEARCH + LINK + "m.links[h].a = 3; m.heads[h] = k.a;",
}


def push_states():
    with tempfile.TemporaryDirectory() as directory:
        for path in [*(ROOT / "src").glob("*.bend"), ROOT / "tests/PushFrame.bend"]:
            shutil.copyfile(path, Path(directory) / path.name)
        subprocess.run(["bend", "PushFrame.bend", "--verdict"], cwd=directory, check=True)


def verify():
    push_states()
    # The time goes to the checkers, which are separate processes.
    with ThreadPoolExecutor() as pool:
        list(pool.map(prove, [ROOT / "examples/bitmap" / name / f"{name}.goose" for name in ("pair", "live", "grow", "nested", "epoch", "dirty")]))
    inner_unsupported()
    unsupported(ROOT / "examples/bitmap/pair/pair.goose")


# Updates that the rule for statements in any order reads, with a part of
# their tree. An i32 column checks the overflow of its own width, and a
# borrowed row is safe while its table keeps its rows.
ADVANCED = ("G.Revise{{G.Member{{0n, 2n}}, G.Pair{{G.Name{{1n}}, G.Pair{{G.Integer{{0n}}, G.Compute32{{S.{}{{}}, "
            "G.Column{{G.Member{{0n, 2n}}, G.Pair{{G.Name{{1n}}, G.Integer{{0n}}}}}}, G.Integer{{1n}}}}}}}}}}")
READ = {
    # The value of a branch is its final record, never its last local.
    "ended": ("if cell < 0 { m.last = 1; let last = m.last; return; } " + WRITES,
              "G.Let{2n, G.Share{G.Member{0n, 3n}}, G.Return{G.Name{0n}}}"),
    "local": ("if cell < 0 { let last = m.last; return; } " + WRITES, "G.Let{2n, G.Share{G.Member{0n, 3n}}, G.Return{G.Name{0n}}}"),
    "row": ("if cell < 0 { " + HELD + "return; } " + WRITES,
            "G.Let{2n, G.Share{G.Index{G.Member{0n, 2n}, G.Name{1n}}}, G.Return{G.Name{0n}}}"),
    "narrow": ("m.keys[cell].root += 1; m.last = 2;", ADVANCED.format("Plus")),
    "lowered": ("m.keys[cell].root -= 1; m.last = 2;", ADVANCED.format("Minus")),
    "unwritten": (HELD + "if key.global { m.last = cell; }",
                  "G.Let{2n, G.Index{G.Member{0n, 2n}, G.Name{1n}},\n    G.If{G.Binary{S.Ne{}, G.Member{2n, 2n}, G.Integer{0n}}, "
                  "G.Update{0n, 3n, G.Name{1n}}, G.Name{0n}}}"),
}


def prove(source):
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", source, source.parent / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        check(module.parent / f"function-{row['root']}")


def unsupported(source):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "unsupported.goose"
        path.write_text(source.read_text() + HELPERS + "".join(
            f"fn {name}(m: Marks&, cell: i64) {{ {body} }}\n" for name, body in ({k: v[0] for k, v in (REJECTED | READ).items()} | LIVE).items()) + "".join(
            f"fn {name}(m: Lists&, h: i64, a: i32, b: i32) {{ {body} }}\n" for name, body in LISTS.items())
            + f"fn held(m: Lists&, h: i64, a: i32, b: i32) {{ {SEARCH + LINK + GROWN}k.a; }}\n"
            + f"fn wide(m: Lists&, h: i64, a: i32, b: i32) {{ {SEARCH + GROWN}a; m.big[h] = 3; }}\n")
        model = subprocess.check_output([ROOT / "gooxedo", "model", "--library", path, "wide"], text=True)
        raw = json.loads(subprocess.check_output(
            [os.environ["GOOSEW"], "--library", "-O2", "--check", "--dump-ir", path]))
    ir = {k: {n["id"]: n for n in raw[k]} for k in capture.TABLES}
    ir["pointer_bytes"], ir["sources"] = raw["pointer_bytes"], raw["sources"]
    capture.capture_root(ir, capture.select(raw, "held")["id"])
    # Both readers now handle resize followed by an i64 array store.
    # This is a projection check only. In this example heads[h] is out
    # of bounds on the path that sets the length to h.
    wide = capture.capture_root(ir, capture.select(raw, "wide")["id"])
    entry = wide.evidence["functions"][0]
    assert entry["emission"]["fits"] == [1] and entry["emission"]["revises"] == [1, 2]
    tree = wide.modules()["Capture.bend"]
    assert "G.Fit{G.Member{0n, 1n}" in tree and "S.apply(~S.fit, S.member(v0, 1n)" in model
    assert "G.Revise{G.Member{0n, 2n}, G.Pair{G.Name{1n}, G.Pair{G.Integer{0n}, G.Integer{3n}}}" in tree
    assert "S.apply(~S.revise, S.member(v0, 2n), S.apply(~S.pair, v1, S.apply(~S.pair, S.word(0n), S.word(3n)))" in model
    for name, (_, part) in READ.items():
        tree = capture.capture_root(ir, capture.select(raw, name)["id"]).modules()["Capture.bend"]
        assert part in tree, (name, tree)
    for table, column, cases in ((2, 2, LIVE), (0, 0, LISTS)):
        for name in cases:
            tree = capture.capture_root(ir, capture.select(raw, name)["id"]).modules()["Capture.bend"]
            place = re.search(r"G\.Share\{G\.Let\{(\d+)n, G\.Name\{1n\}, G\.Second\{", tree)
            read = f"G.Column{{G.Member{{0n, {table}n}}, G.Pair{{G.Name{{{place[1]}n}}, G.Integer{{{column}n}}}}}}"
            assert read in tree and f"G.Member{{{place[1]}n, " not in tree, (name, tree)
    for name, (_, expected) in REJECTED.items():
        root = capture.select(raw, name)
        try:
            capture.capture_root(ir, root["id"])
        except ValueError as error:
            assert expected in str(error), (name, error)
        else:
            raise AssertionError(f"accepted {name}")
    print("Rejected", len(REJECTED), "unsupported updates, and read", len(LIVE | LISTS), "names of rows that can change")


def quotes(folder):
    """A raw quote that leaves its block could hide live code after it."""
    book = (folder / "Proof.bendtt").read_text()
    assert kernel.audit_quotes(book) == 2
    opening = "(.Wasm_3a_Unentered, ("
    start = book.index(opening, book.index("\nTarget_3a_code")) + len(opening)
    store = "20002802004200370300"
    for raw, expected in (("0b" + store + "0240", "unterminated loop|leaves its block"), ("0c000b0b" + store + "02400340", "leaves its block"),
                          (store + "02400b", None), ("05", "misplaced else"), ("0240", "unterminated loop"), ("fc0b00", "bulk")):
        term = kernel.vector(map(kernel.nat, bytes.fromhex(raw)))
        changed = book[:start] + term + ", ()))\n\nTarget_3a_tail : Nat =\n  (.Zero, ())\n"
        try:
            kernel.audit_quotes(changed)
        except ValueError as error:
            assert expected and re.search(expected, str(error)), (raw, error)
        else:
            assert expected is None, raw
    for text in ("(.Wasm_3a_Unentered, (x0, ()))", "λ{.Wasm_3a_Unentered: x0}", "(.Con, (.Wasm_3a_Unentered, ()))"):
        try:
            kernel.audit_quotes(book + f"\n\nBACKEND_3a_extra : Nat =\n  {text}\n")
        except ValueError as error:
            assert "quote" in str(error), error
        else:
            raise AssertionError(f"accepted {text}")
    print("Rejected raw quotes that leave their block")


INNER = """
struct Fixed { depths: const i64[>..]&, slots: const i32[>..]&, own: i64[>..]&, size: i64 }
struct Other { slots: const i32[>..]& }
root struct Holders { fixed: Fixed, other: Other, bits: u64[>..], last: i64 }
"""
INNER_REJECTED = {
    "stored": ("h.fixed.own[key] = 1; h.bits[key] = 0;", "expected one exclusive fixed-length table|expected a borrowed const table|expected implicit dereference"),
    "writable": ("h.last = h.fixed.own[key]; h.bits[key] = 0;", "expected a borrowed const table"),
    "scalar": ("h.last = h.fixed.size; h.bits[key] = 0;", "expected implicit dereference"),
    "both": ("h.last = h.fixed.depths[key] + (h.other.slots[key] as i64); h.bits[key] = 0;", "tables of two embedded records"),
}
# Without a write to a table this is an ordinary update of one field.
INNER_READ = "fn read_only(h: Holders&, key: i64) { h.last = h.fixed.depths[key]; }\n"
# A function that writes nothing reads the tables of any borrowed parent.
INNER_QUERIES = """
fn depth(h: const Holders&, key: i64) -> i64 { return h.fixed.depths[key]; }
fn deeper(h: Holders&, key: i64) -> i64 { return depth(h, key) + h.fixed.depths.len; }
"""
# These read an array that the caller may lend a second time, or two records.
INNER_QUERIES_REJECTED = {
    "taken": ("-> i64 { return h.fixed.own[key]; }", "expected a borrowed const table"),
    "pair": ("-> i64 { return h.fixed.depths[key] + (h.other.slots[key] as i64); }", "tables of two embedded records"),
    "noted": ("{ h.last = depth(h, key); }", "beside a table of an embedded record|expected fixed-length embedded tables"),
    "marked": ("{ if depth(h, key) == 0 { h.bits[key] = 0; } }", "beside a table of an embedded record|expected fixed-length embedded tables"),
}


def inner_unsupported():
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "inner.goose"
        path.write_text(INNER + "".join(
            f"fn {name}(h: Holders&, key: i64) {{ {body} }}\n" for name, (body, _) in INNER_REJECTED.items()) + INNER_READ
                        + INNER_QUERIES + "".join(
            f"fn {name}(h: Holders&, key: i64) {body}\n" for name, (body, _) in INNER_QUERIES_REJECTED.items()))
        raw = json.loads(subprocess.check_output(
            [os.environ["GOOSEW"], "--library", "-O2", "--check", "--dump-ir", path]))
    ir = {k: {n["id"]: n for n in raw[k]} for k in capture.TABLES}
    ir["pointer_bytes"], ir["sources"] = raw["pointer_bytes"], raw["sources"]
    for name, (_, expected) in (INNER_REJECTED | INNER_QUERIES_REJECTED).items():
        try:
            capture.capture_root(ir, capture.select(raw, name)["id"])
        except ValueError as error:
            assert re.search(expected, str(error)), (name, error)
        else:
            raise AssertionError(f"accepted {name}")
    update = capture.capture_root(ir, capture.select(raw, "read_only")["id"])
    assert not update.keyed and not update.stores, (update.keyed, update.stores)
    for name in ("depth", "deeper"):
        query = capture.capture_root(ir, capture.select(raw, name)["id"])
        assert [f["name"] for f in query.records[0]["observed"]] == ["fixed.depths"], name
    print("Rejected", len(INNER_REJECTED) + len(INNER_QUERIES_REJECTED), "uses of embedded records")


def check_inner(folder, receipt):
    """The slot table is read through a record stored in the updated one."""
    signature = receipt["signature"]
    assert signature["keyed"] == [1]
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    fields = body.records[0]["fields"]
    reads = [n for n in nodes.values() if n["kind"] == 21 and nodes[n["left"]]["kind"] == 21]
    assert len(reads) == 2
    changes = []
    for access in reads:
        holder = nodes[access["left"]]
        field = nodes[access["symbol"]]
        depths = nodes[ir["types"][holder["type_id"]]["first"]]
        changes.extend([(access, "symbol", depths["id"]), (access, "type_id", depths["type_id"]), (access, "symbol", fields[1]),
                        (holder, "symbol", fields[1]), (holder, "type_id", 5), (field, "integer", 0),
                        (ir["types"][access["type_id"]], "flags", 0)])
    reject_ir(ir, root, changes)

    path = folder / "capture.json"
    original = path.read_bytes()

    def shift(field):
        field["offset"] -= 4

    def rename(field):
        field["ordinal"] -= 1

    def outer(field):
        field["through"] = 1

    def loose(field):
        del field["through"]

    try:
        for change in (shift, rename, outer, loose):
            evidence, claim = json.loads(original), copy.deepcopy(signature)
            for layout in (evidence["functions"][0]["projected"], claim["projected"]):
                change(next(f for f in layout["observed"] if "through" in f))
            path.write_text(json.dumps(evidence))
            try:
                kernel.audit(folder, receipt["wasm"], claim, "hold", receipt.get("contracts"))
            except ValueError as error:
                assert "differs from proof signature" not in str(error), error
            else:
                raise AssertionError(f"accepted evidence after {change.__name__}")
        # A store through the borrowed table must not go unseen.
        evidence = json.loads(original)
        store = next(n for n in evidence["nodes"] if n["kind"] == 36 and nodes[n["left"]]["kind"] == 22)
        element = next(n for n in evidence["nodes"] if n["kind"] == 22 and nodes[n["left"]]["type_id"] == reads[0]["type_id"]
                       or n["kind"] == 22 and n["type_id"] == 4)
        fresh = max(nodes) + 1
        evidence["nodes"].append(store | {"id": fresh, "left": element["id"]})
        path.write_text(json.dumps(evidence))
        try:
            kernel.audit(folder, receipt["wasm"], signature, "hold", receipt.get("contracts"))
        except ValueError as error:
            assert "expected reads of a borrowed const table" in str(error), error
        else:
            raise AssertionError("accepted a store through the borrowed table")
    finally:
        path.write_bytes(original)
    reject_wasm(folder, receipt, CHANGES["hold"], "Target.execution")


def check_push(folder, receipt):
    """One integer goes in a free row, after a store to another table."""
    name, signature = receipt["function"], receipt["signature"]
    ir, root, body = checked_rows(folder)
    nodes, tokens = ir["nodes"], ir["tokens"]
    fields = body.records[0]["fields"]
    push = next(n for n in nodes.values() if n["kind"] == 20 and tokens[n["token"]]["text"] == "push")
    table = nodes[push["first"]]
    item, store = nodes[table["next"]], next(n for n in nodes.values() if n["kind"] == 36)
    column = nodes[store["left"]]
    pushed = fields.index(table["symbol"])
    reject_ir(ir, root, [
        (table, "symbol", fields[0]), (table, "type_id", 5), (table, "next", -1), (item, "next", store["right"]),
        (item, "type_id", 5), (push, "symbol", root), (push, "first", item["id"]), (tokens[push["token"]], "text", "pop"),
        (store, "integer", 26), (store, "symbol", root), (column, "symbol", fields[0]),
        (nodes[column["left"]], "third", item["id"])])

    path = folder / "capture.json"
    original = path.read_bytes()

    def rejected(change, expected):
        evidence, claim = json.loads(original), copy.deepcopy(signature)
        change(evidence, claim)
        path.write_text(json.dumps(evidence))
        try:
            kernel.audit(folder, receipt["wasm"], claim, name, receipt.get("contracts"))
        except ValueError as error:
            assert re.search(expected, str(error)), error
        else:
            raise AssertionError(f"accepted evidence that should fail with {expected}")

    def listed(pushes):
        def change(evidence, claim):
            evidence["functions"][0]["pushes"] = pushes
        return change

    def unlisted(evidence, claim):
        del evidence["functions"][0]["pushes"]

    def unmarked(evidence, claim):
        for layout in (evidence["functions"][0]["projected"], claim["projected"]):
            del next(f for f in layout["observed"] if f["ordinal"] == pushed)["table"]["push"]

    def twice(evidence, claim):
        evidence["nodes"].append(push | {"id": max(nodes) + 1, "next": -1})

    def other(evidence, claim):
        fresh = max(nodes) + 1
        evidence["nodes"] += [table | {"id": fresh, "symbol": fields[next(
            i for i, f in enumerate(fields) if i != pushed and nodes[f]["type_id"] == table["type_id"])]},
            push | {"id": fresh + 1, "first": fresh, "next": -1}]

    try:
        for pushes in ([], [0], [pushed, pushed], [float(pushed)], None):
            rejected(listed(pushes), "invalid pushes")
        rejected(unlisted, "invalid layout for an update of several tables")
        rejected(unmarked, "inconsistent projected record fields")
        rejected(twice, "second push to one array")
        rejected(other, "invalid pushes")
    finally:
        path.write_bytes(original)
    # The number of raw branches tells which storage the push uses, even
    # if the claim and the inputs of the theorem agree on the other one.
    target = receipt["wasm"]
    claim = target | {"push_arena": not target["push_arena"]}
    book = folder / "Proof.bendtt"
    original = book.read_text()
    room = "(.Wasm_3a_Spare, ((.%s, ()), ()))"
    start = original.index("\nTarget_3a_inputs")
    assert original.count(room % target["push_arena"], start) == 1
    changed = original[:start] + original[start:].replace(room % target["push_arena"], room % claim["push_arena"])
    try:
        for text, expected in ((original, "unexpected Target.inputs"),
                               (changed, "wrong storage for a pushed array")):
            book.write_text(text)
            try:
                kernel.audit(folder, claim, signature, name, receipt.get("contracts"))
            except ValueError as error:
                assert expected in str(error), error
            else:
                raise AssertionError("accepted another storage for the pushed array")
    finally:
        book.write_text(original)
    reject_wasm(folder, receipt, CHANGES[name], "Target.execution")


def check_live(folder):
    """life_set_live writes twelve arrays and six numbers, also through a helper with loops."""
    receipt = json.loads((folder / "receipt.json").read_bytes())
    ir, root, body = checked_rows(folder)
    nodes, tokens = ir["nodes"], ir["tokens"]
    fields = body.records[0]["fields"]
    functions = body.evidence["functions"]
    declared = [n["id"] for n in body.evidence["nodes"]]
    changes = []
    for store in [nodes[i] for i in declared if nodes[i]["kind"] == 36]:
        changes.extend([(store, "integer", 38), (store, "symbol", root), (tokens[store["token"]], "text", "?")])
        place = nodes[store["left"]]
        if place["kind"] == 22 and place["symbol"] in fields:
            # A bit joins the word that it was read from, and no other field.
            changes.append((place, "symbol", fields[0]))
    for push in [nodes[i] for i in declared if nodes[i]["kind"] == 20 and tokens[nodes[i]["token"]]["text"] == "push"]:
        changes.extend([(tokens[push["token"]], "text", "pop"), (push, "symbol", root), (nodes[push["first"]], "next", -1)])
    assert len(functions) == 3 and len(changes) > 40
    reject_ir(ir, root, changes)

    # Leave out one store at a time. The body keeps its length and its
    # types, and the comparison with the model has to notice every store.
    data, target = (folder / "Module.wasm").read_bytes(), receipt["wasm"]
    # At -O0 the two dirty-list updates live in separate functions.
    # Count their stores with the root's, leaving runtime helpers alone.
    dirty = {"life_mark_dirty_gcell", "life_mark_dirty_groot"}
    helpers = [fn for fn in target["callees"] if fn["name"] in dirty]
    assert {fn["name"] for fn in helpers} == (dirty if target["optimization"] == 0 else set())
    store = re.compile(rb"(?:\x37\x03|\x36\x02|\x3a\x00)[\x00\x04]")

    def positions(fn):
        return [m.start() for m in store.finditer(data, fn["instruction_offset"], fn["end_offset"])]

    stores = positions(target)
    # A loop that lengthens a table has three stores in a row. No state of
    # the theorem or of the test enters it.
    grown = {at + k for at in stores if data[at] == 0x37 and data[at + 7:at + 9] == b"\x36\x02" for k in (0, 7, 14)}
    kept = [at for at in stores if at not in grown]
    for helper in helpers:
        writes = positions(helper)
        assert len(writes) == 4, helper["name"]
        kept.extend(writes)
    assert len(grown) == 18 and len(kept) == 32, (len(grown), len(kept))

    def omit(at):
        with tempfile.TemporaryDirectory() as work:
            case = Path(work)
            shutil.copyfile(folder / "receipt.json", case / "receipt.json")
            altered = bytearray(data)
            altered[at:at + 3] = b"\x1a\x1a\x01"
            (case / "Module.wasm").write_bytes(altered)
            # A stalled child must fail its own check and identify the
            # omitted store. Only the expected memory mismatch counts.
            try:
                run = subprocess.run(["node", ROOT / "tests/wasm.mjs", case],
                                     capture_output=True, text=True, timeout=90)
            except subprocess.TimeoutExpired as exc:
                raise AssertionError(f"life_set_live store omission at byte {at} timed out after {exc.timeout}s") from exc
            mismatch = re.search(r"^AssertionError \[ERR_ASSERTION\]: cell \d+ set to ([01])(?:, stale (\w+))?$",
                                 run.stderr, re.MULTILINE)
            assert run.returncode == 1 and mismatch, (
                f"undetected or invalid store omission at {at} (exit {run.returncode}): {run.stderr}")
            return mismatch.groups() if mismatch[2] else None

    with ThreadPoolExecutor(int(os.environ.get("GOOXEDO_JOBS", "1"))) as pool:
        stale = [item for item in pool.map(omit, kept) if item]
    expected = [(bit, field) for bit in "01" for field in ("live_words", "live_holder_words", "local_holder_words")]
    assert sorted(stale) == sorted(expected), stale
    print("Rejected", len(kept), "bodies that leave out one store, among them six that keep an old summary")

def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    if name == "hold":
        return check_inner(folder, receipt)
    if name in ("mark_cell", "mark_root"):
        subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
        return check_push(folder, receipt)
    signature = receipt["signature"]
    assert signature["keyed"] == [0, 1, *([2] if name in ("set_live", "set_cell") else [])] and "revision" not in signature
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)

    ir, root, body = checked_rows(folder)
    nodes, tokens = ir["nodes"], ir["tokens"]
    fields = body.records[0]["fields"]
    changes = []
    for store in [n for n in nodes.values() if n["kind"] == 36]:
        index = nodes[store["left"]]
        if index["kind"] == 21 and nodes[index["left"]]["kind"] == 22:
            # A column of a record row. The flag cannot come from an integer.
            column, index = index, nodes[index["left"]]
            table = nodes[index["left"]]
            changes.extend([(store, "integer", 32), (store, "symbol", root), (store, "right", table["id"]),
                            (column, "type_id", 4 if column["type_id"] == 5 else 5), (column, "symbol", fields[0]), (index, "third", index["right"]),
                            (index, "type_id", 5), (table, "symbol", fields[1 if table["symbol"] == fields[0] else 0]), (table, "type_id", 9)])
            if store["integer"] == 26:
                # Neither a plain store nor a subtraction reads and adds.
                changes.extend([(store, "integer", 36), (store, "integer", 27), (tokens[store["token"]], "text", "=")])
            continue
        if index["kind"] == 21:
            changes.extend([(index, "symbol", fields[0]), (store, "integer", 38)])
            continue
        member = nodes[index["left"]]
        other = fields[1 - fields.index(member["symbol"])]
        changes.extend([(store, "integer", 36), (store, "symbol", root), (store, "right", index["right"]),
                        (index, "type_id", 5), (index, "third", index["right"]), (index, "integer", 1),
                        (member, "symbol", other), (member, "type_id", 9)])
    writable = []
    for local in [n for n in nodes.values() if n["kind"] == 10 and n["type_id"] in ir["types"]
                  and ir["types"][n["type_id"]]["kind"] == 7]:
        index = nodes[nodes[local["right"]]["left"]]
        member = nodes[index["left"]]
        changes.extend([(local, "flags", local["flags"] | 1), (index, "third", index["right"]),
                        (member, "symbol", fields[0])])
        writable.append((ir["types"][local["type_id"]], "flags", 0))
    # A writable borrow has its own reading, but cannot reuse a const declaration.
    if writable:
        reject_stale_source(folder, ir, root, body, writable)
    # A local of a branch must keep its type and end there. A `var` that never
    # changes is the same program, but only the rule for statements in any order reads it.
    names = [n for n in nodes.values() if n["kind"] == 10 and n["type_id"] in (5, 9)]
    inner = [n for n in names if tokens[n["token"]]["text"] == "group"]
    for local in inner:
        local["flags"] |= 1
        assert capture.capture_root(ir, root).reading == "=", name
        local["flags"] ^= 1
    for local in names:
        changes.append((local, "type_id", 14 - local["type_id"]))
    if inner:
        uses = {n["symbol"]: n for n in nodes.values() if n["kind"] == 17}
        changes.append((uses[inner[1]["symbol"]], "symbol", inner[0]["symbol"]))
    loops = [n for n in nodes.values() if n["kind"] == 28]
    for loop in loops:
        push = nodes[nodes[loop["right"]]["first"]]
        table = nodes[push["first"]]
        zero = nodes[table["next"]]
        changes.extend([(loop, "third", loop["left"]), (loop, "right", nodes[loop["right"]]["first"]), (zero, "integer", 1),
                        (table, "symbol", fields[1 - fields.index(table["symbol"])]), (table, "next", -1), (push, "symbol", nodes[nodes[table["left"]]["left"]]["symbol"])])
    reject_ir(ir, root, changes)

    # The writable tables are part of the checked declaration. Dropping one
    # or claiming a third must fail even if the signature agrees.
    evidence = json.loads((folder / "capture.json").read_bytes())
    path = folder / "capture.json"
    original = path.read_bytes()
    try:
        for keyed in ([0], [1], [1, 0], [0, 1, 2, 3], [0, 2], *([[0, 1]] if name in ("set_live", "set_cell") else []), [0, 0, 1], [False, True], [], None):
            changed, claim = copy.deepcopy((evidence, signature))
            changed["functions"][0]["keyed"] = claim["keyed"] = keyed
            # Clear the matching write role too, so no other table disagrees.
            for layout in (changed["functions"][0]["projected"], claim["projected"]):
                for field in layout["observed"]:
                    if "table" in field and field["ordinal"] not in (keyed or []):
                        field["table"].pop("revise", None)
            path.write_text(json.dumps(changed))
            try:
                kernel.audit(folder, receipt["wasm"], claim, name, receipt.get("contracts"))
            except ValueError as error:
                assert "differs from proof signature" not in str(error), error
            else:
                raise AssertionError(f"accepted writable tables {keyed}")

        # Every growth loop is listed and holds every push.
        if loops:
            fresh = max(nodes) + 1
            push = nodes[nodes[loops[0]["right"]]["first"]]
            for count, extra in ((0, []), (1, []), (3, []), (True, []), (2, [push | {"id": fresh, "next": -1}])):
                changed = copy.deepcopy(evidence)
                changed["functions"][0]["idle_loops"] = count
                changed["nodes"] += extra
                path.write_text(json.dumps(changed))
                try:
                    kernel.audit(folder, receipt["wasm"], signature, name, receipt.get("contracts"))
                except ValueError as error:
                    # An unlisted push makes its array one that must have room.
                    assert ("inconsistent projected record fields" if extra else "growth") in str(error), error
                else:
                    raise AssertionError(f"accepted {count} growth loops")

        # An added column must be read and added, not replaced or subtracted.
        for store in [n for n in evidence["nodes"] if n["kind"] == 36 and n["integer"] == 26
                      and nodes[nodes[n["left"]]["left"]]["kind"] == 22]:
            for key, wrong in (("integer", 36), ("integer", 27), ("symbol", root), ("right", nodes[nodes[store["left"]]["left"]]["left"])):
                changed = copy.deepcopy(evidence)
                next(n for n in changed["nodes"] if n["id"] == store["id"])[key] = wrong
                path.write_text(json.dumps(changed))
                try:
                    kernel.audit(folder, receipt["wasm"], signature, name, receipt.get("contracts"))
                except ValueError as error:
                    assert "invalid existing-row assignment" in str(error), error
                else:
                    raise AssertionError(f"accepted an addition with another {key}")

        # Stores that no table recognizes must fail, not go unseen.
        stores = [n for n in evidence["nodes"] if n["kind"] == 36]
        columns = [n for n in stores if nodes[n["left"]]["kind"] == 21 and nodes[nodes[n["left"]]["left"]]["kind"] == 22]
        table = next(iter(columns), None) or next(n for n in stores if nodes[n["left"]]["kind"] == 22)
        element = nodes[nodes[table["left"]]["left"] if columns else table["left"]]
        loose = next(n for n in evidence["nodes"] if n["kind"] == 17)
        fresh = max(n["id"] for n in evidence["nodes"]) + 1
        whole = element["type_id"] if columns else 1000
        for label, target in (("whole row", element | {"type_id": whole}),
                              ("slice", element | {"third": element["right"]}),
                              ("local row", nodes[element["left"]] | {"left": loose["id"]})):
            changed = copy.deepcopy(evidence)
            changed["nodes"] += [target | {"id": fresh}, table | {"id": fresh + 1, "left": fresh}]
            path.write_text(json.dumps(changed))
            try:
                kernel.audit(folder, receipt["wasm"], signature, name, receipt.get("contracts"))
            except ValueError as error:
                print("Rejected a store through a", label, "-", error)
            else:
                raise AssertionError(f"accepted a store through a {label}")
    finally:
        path.write_bytes(original)
    try:
        kernel.audit(folder, receipt["wasm"], signature | {"keyed": [False, True]}, name, receipt.get("contracts"))
    except ValueError as error:
        assert "differs from proof signature" in str(error), error
    else:
        raise AssertionError("accepted Booleans as table ordinals")
    if name == "reserve":
        quotes(folder)
        # The proof holds for every literal in the second guard, so a wrong
        # one fails where it is compared with the source's 64.
        reject_wasm(folder, receipt, CHANGES[name], "any")
        reject_wasm(folder, receipt, [("count 65 words in a group", "42c000", "42c100")], "linked")
        return
    # The front end can spend minutes printing a wrong pair of masks.
    reject_wasm(folder, receipt, CHANGES[name], "Target.execution")
