"""Exercise the rebuild and the extension of the type index and reject changed bodies."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from trusted import kernel, wasm
from trusted.capture import capture_root
from trusted.layout import Reader

TESTS = Path(__file__).resolve().parent


def source(folder):
    ir, root, body = checked_rows(folder)
    nodes, tokens = ir["nodes"], ir["tokens"]
    tree = body.modules()["Capture.bend"]

    def below(i):
        while i in nodes:
            yield nodes[i]
            for k in ("left", "right", "first"):
                yield from below(nodes[i][k])
            i = nodes[i]["next"]

    own = list(below(nodes[root]["right"]))
    double, scan = (n for n in own if n["kind"] == 28)
    fill, = (n for n in own if n["kind"] == 29)
    size, row_id = (n for n in own if n["kind"] == 10)
    calls = {}
    for n in own:
        if n["kind"] == 20:
            calls.setdefault(tokens[n["token"]]["text"], []).append(n)
    clear, = calls["clear"]
    resize, = calls["resize"]
    push, = calls["push"]
    first, second = calls["type_link"]
    shift, step = (n for n in own if n["kind"] == 36)
    bounds, old = nodes[fill["left"]], nodes[fill["right"]]
    test = nodes[scan["left"]]
    indexed, types = nodes[test["left"]], nodes[test["right"]]

    def argument(call, k):
        n = nodes[call["first"]]
        for _ in range(k - 1):
            n = nodes[n["next"]]
        return n

    other = argument(push, 1)["symbol"]
    reject_ir(ir, root, [
        # The size is a mutable i64 local, the row number a constant one.
        (size, "flags", 256), (size, "type_id", 4), (row_id, "type_id", 4),
        # Both loops and the range keep their form.
        (double, "kind", 27), (bounds, "integer", 53), (nodes[bounds["left"]], "integer", 1),
        (shift, "integer", 38), (shift, "left", indexed["id"]), (step, "integer", 27),
        (nodes[double["left"]], "integer", 41), (test, "integer", 41),
        # The table is cleared before it is enlarged, and only that one.
        (clear, "next", resize["next"]), (argument(clear, 1), "symbol", other), (argument(resize, 1), "symbol", other),
        (clear, "next", fill["id"]),
        # The two linked tables and the counter are the ones of the record.
        (argument(push, 1), "symbol", argument(clear, 1)["symbol"]), (nodes[step["left"]], "symbol", other),
        (argument(first, 2), "symbol", row_id["symbol"]), (argument(second, 2), "symbol", size["symbol"]),
        (argument(first, 1), "symbol", size["symbol"]),
    ])

    # One step in place of a loop is a legal program with another tree. So is another number,
    # except where the capture fixes it: the factor and the shift of the doubling and the start of the range.
    def another(*changes):
        prior = [row[key] for row, key, _ in changes]
        for row, key, value in changes:
            row[key] = value
        try:
            legal = capture_root(ir, root).modules()["Capture.bend"]
            assert legal != tree, changes
        except ValueError:
            legal = None
        for (row, key, _), value in zip(changes, prior):
            row[key] = value
        return legal is not None

    assert another((scan, "kind", 27))
    numbers = [n for n in own if n["kind"] == 12]
    legal = sum(another((n, "integer", n["integer"] + 1), (tokens[n["token"]], "text", str(n["integer"] + 1)))
                for n in numbers)
    print("Distinguished", legal, "and rejected", len(numbers) - legal, "changed numbers in the source")
    assert (len(numbers), legal) == (8, 3)
    assert capture_root(ir, root).modules()["Capture.bend"] == tree


def signature(folder, receipt):
    """The kernel derives the roles of the tables again from the archived rows."""
    raw = (folder / "capture.json").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()

    def audit(change=None):
        cap, sig = json.loads(raw), json.loads(json.dumps(receipt["signature"]))
        target = json.loads(json.dumps(receipt["wasm"]))
        if change:
            change(cap["functions"][0], sig)
        kernel.audit_inputs(proof, sig, cap, receipt["function"], target)

    def role(**changes):
        def change(function, sig):
            function["rebuild"] = sig["rebuild"] = {**sig["rebuild"], **changes}
        return change

    def table(function, name):
        entry, = (f["table"] for f in function["projected"]["observed"] if f["name"] == name)
        return entry

    audit()
    changes = [
        ("no roles", lambda f, s: (f.pop("rebuild"), s.pop("rebuild"))),
        ("roles missing from the receipt", lambda f, s: s.pop("rebuild")),
        ("roles missing from the capture", lambda f, s: f.pop("rebuild")),
        ("exchanged tables", role(table=17, rows=16)), ("exchanged extent", role(extent=16, table=5)),
        ("rebuilt extent", role(table=5)), ("another counter", role(count=19)), ("Boolean counter", role(count=True)),
        ("an unknown role", role(spare=1)), ("a list update", lambda f, s: f.update(rewrites=[16, 17])),
        ("another loop bound", lambda f, s: f["extent"].update(field=16)),
        ("no loop bound", lambda f, s: f.pop("extent")),
        ("buckets that are not cleared", lambda f, s: table(f, "type_buckets").pop("clear")),
        ("buckets that never grow", lambda f, s: table(f, "type_buckets").pop("refill")),
        ("read-only buckets", lambda f, s: table(f, "type_buckets").pop("revise")),
        ("links without new rows", lambda f, s: table(f, "type_links").pop("append")),
        ("read-only links", lambda f, s: table(f, "type_links").pop("revise")),
        ("written types", lambda f, s: table(f, "types").update(revise=True)),
        ("wrong stride", lambda f, s: table(f, "type_links").update(stride=24)),
        ("a result", lambda f, s: f.update(results=[5])),
    ]
    for label, change in changes:
        try:
            audit(change)
        except (KeyError, ValueError, IndexError):
            pass
        else:
            raise AssertionError(f"accepted {label}")
    print("Rejected", len(changes), "changes to the rebuilt tables")


SMALL = """struct Bucket { head: i64, tail: i64 }
struct Link { next: i64, hash: i64 }
struct State { rows: i64[>..]&, heads: Bucket[>..]&, links: Link[>..]&, done: i64, spare: i64 }
fn mix(s: const State&, id: i64) -> i64 { return s.rows[id]; }
fn link(s: State&, id: i64) {
  let b = s.links[id].hash & (s.heads.len - 1);
  s.links[id].next = s.heads[b].head;
  s.heads[b].head = id;
}
"""
GROW = """if s.done == s.rows.len { return; }
if s.heads.len < s.rows.len {
  var size = 1024;
  while size < 2 * s.rows.len { size <<= 1; }
  s.heads.clear(); s.heads.resize(size, Bucket { head: -1, tail: -1 });
  for id in 0..s.done { link(s, id); }
}
"""
SCAN = """while s.done < s.rows.len {
  let id = s.done;
  s.links.push(Link { next: -1, hash: mix(s, id) });
  link(s, id);
  s.done += 1;
}
"""


SHAPES = [
    (GROW + SCAN, True),
    # The table is cleared before it is enlarged, to any size and with any row.
    (GROW.replace("s.heads.clear(); ", "") + SCAN, False),
    (GROW.replace("tail: -1", "tail: 0") + SCAN, True),
    (GROW.replace("resize(size", "resize(size + 1") + SCAN, True),
    # Only the doubling loop computes the size.
    (GROW.replace("<<= 1", "<<= 2") + SCAN, False), (GROW.replace("size < 2", "size <= 2") + SCAN, False),
    (GROW.replace("2 * s", "3 * s") + SCAN, False),
    # The bound of the relinks and the numbers and the order of a pass are part of the meaning.
    (GROW.replace("0..s.done", "0..s.rows.len") + SCAN, True),
    (GROW + SCAN.replace("s.done += 1", "s.done += 2"), True),
    (GROW + SCAN.replace("next: -1", "next: 0"), True),
    # The new size lives until the end of its block, so an outer local cannot take it.
    (GROW.replace("var size = 1024;\n  while", "while").replace("if s.heads", "var size = 1024;\nif s.heads", 1) + SCAN, False),
    (GROW.replace("  while size", "  if s.done < 5 { while size").replace("<<= 1; }", "<<= 1; } s.heads.clear(); }") + SCAN, False),
    # Only the bound of the last loop is counted.
    (GROW + SCAN.replace("s.done += 1;", "s.spare += 1;"), False),
    (GROW + SCAN.replace("  link(s, id);\n  s.done += 1;", "  s.done += 1;\n  link(s, id);"), True),
]


def shapes():
    """Capture only the rebuild whose meaning the interpreter states, and keep other rebuilds apart."""
    models = set()
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "shapes.goose"
        for body, legal in SHAPES:
            path.write_text(f"{SMALL}fn sync(s: State&) {{ {body} }}\n")
            run = subprocess.run([TESTS.parent / "gooxedo", "model", "--library", path, "sync"],
                                 capture_output=True, text=True)
            if (run.returncode == 0) != legal or "Traceback" in run.stderr or "goosew failed" in run.stderr:
                raise AssertionError(f"{body}: {run.stdout[-300:]}{run.stderr[-600:]}")
            if legal:
                models.add(run.stdout)
    assert len(models) == sum(legal for _, legal in SHAPES)
    print("Rejected", len(SHAPES) - len(models), "unsupported rebuilds and distinguished", len(models))


def bodies(folder, receipt):
    """Run small bodies made of the code in Module.wasm.

    The proof can reject a changed body only because its lemmas quote the
    original one. These cases ask the interpreter.
    """
    target = receipt["wasm"]
    body = (folder / "Module.wasm").read_bytes()[target["instruction_offset"]:target["end_offset"] - 1].hex()
    header = "200041f60210fd1741c4006a410410fd17410410fd17280200411810fd17210b"
    start, end = body.index("4100210c200b200c360204"), "210c200b280208200c360200"
    clear = header + body[start:body.index(end, start) + len(end)]
    count = "200041f60210fd1741cc006a410810fd17410810fd17"
    # One bucket at first keeps the filled table small.
    small = body.replace("4280082103", "42012103")
    fill = "4110fc0a0000"
    assert small != body and small.count(fill) == 2
    head, first, rest = small.partition(fill)

    def result(types, buckets, links, count):
        def rows(xs):
            text = "Nil{}"
            for x, y in reversed(xs):
                text = f"Con{{Con{{{x}n, Con{{{y}n, Nil{{}}}}}}, {text}}}"
            return f"S.Table{{{text}}}"
        cells = "".join(f"Con{{Con{{{x}n, Nil{{}}}}, " for x in types)
        return (f"S.Good{{S.Field{{5n, S.Table{{{cells}Nil{{}}{'}' * len(types)}}}, S.Field{{16n, {rows(buckets)}, "
                f"S.Field{{17n, {rows(links)}, S.Field{{18n, S.Word{{{count}n}}, S.EmptyRecord{{}}}}}}}}}}}}")

    # Drop the checked address in the loop and use a copy from another local.
    loop = "201120134104746a2114"
    assert small.count(loop) == 1
    enter = "4100211302400340"
    assert small.count(enter) == 1
    def copied(local):
        return small.replace(enter, "20112109" + enter).replace(loop, f"20111a{local}20134104746a2114")

    # Copies of the counter and the bound look like the start of a visit.
    visit = "2013200f4f0d012011"
    assert small.count(visit) == 1
    def hidden(code):
        return small.replace(visit, visit + code + "200f210f20132113")

    old, new, minus = "[[1n]],[[5n,6n],[7n,8n]],[],0n", "[[0n]],[],[],0n", (1 << 64) - 1
    empty = result([1], [], [], 0)
    full = result([0], [(0, 0), (minus, minus)], [(minus, 7970487399031501762)], 1)
    cases = [
        ("cleared table", clear, old, empty),
        ("both header words after the clear", clear + count + "200b290300422088370300", old, empty),
        ("rebuild", small, new, full),
        ("checked address of the fill", copied("2011"), new, full),
        ("another address of the fill", copied("2009"), new, None),
        ("changed source of the fill", head + first + "200c4207370300" + rest, new, None),
        *((f"{label} hidden in the fill", hidden(code), new, None) for label, code in (
            ("local", "42072103"), ("base", "41002111"), ("saved frame", "4100210a"), ("bound", ""))),
        ("moved frame in the fill", head + first + "23002400" + rest, new, None),
    ]
    arities = dict(target["calls"])
    terms = ["import Base", "import ./Wasm.bend as W", "import ./Semantics.bend as S", "import ./Signed.bend as Z",
             "import ./Target.bend as Target"]
    for i, (_, code, inputs, _) in enumerate(cases):
        quoted = wasm.Body.read(Reader(bytes.fromhex(code) + b"\x0b"), arities.get, [], None, False).declaration(None)
        quoted = re.sub(r"\bcode(\w*)\(\)", rf"body{i}\1()", quoted.split("law encoding")[0])
        terms += [re.sub(r"\bcallee(\d+)\(\)", r"Target.callee\1()", quoted),
                  f"def answer{i}() -> S.Value:\n"
                  f"  W.run_index(body{i}(),Target.inputs({inputs},0n,0n,0n,0n,0n,0n,0n),64n,[[1n]])\n"]
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        path = case / "Target.bend"
        path.write_text(path.read_text().split("law linkage:")[0])
        (case / "Cases.bend").write_text("\n".join(terms) + "\n")
        subprocess.run(["bend", "Cases.bend", "-o", "Cases.bendtt"], check=True, cwd=case)
        sys.setrecursionlimit(100000)
        text = (case / "Cases.bendtt").read_text()
        for i, (label, *_, answer) in enumerate(cases):
            # The reduction limit applies to each case.
            book = ClosedBook(text)
            value = book.quote(book.invoke(f"answer{i}", ())).pretty()
            assert value == (answer or "S.Fault{}"), (label, value)
    print("Interpreted", len(cases), "rebuild bodies")


# Every changed body still validates. Its first failing lemma is the goal.
CHANGES = {
    "test": [("new types", "51450d000c01", "53450d000c01")],
    "short": [("bucket count", "53450d00428008", "57450d00428008"), ("first size", "4280082103", "4280102103")],
    "doubled": [("doubling", "4201862103", "4202862103"), ("doubling limit", "7e53450d01", "7e57450d01")],
    "wipe": [("cleared length", "4100210c200b200c36", "4101210c200b200c36"),
             ("empty bucket", "200a220c210d427f2104", "200a220c210d42002104")],
    "relink_loop": [("relink limit", "20032004590d01", "20032004550d01")],
    "opened": [("append limit", "42208853450d01", "42208857450d01"),
               ("new link", "41106a220c210d427f2104", "41106a220c210d42002104")],
    "seeded": [("array kind", "4205520d00427f2108", "4206520d00427f2108"),
               ("array declaration", "0d00427f2108", "0d0042002108")],
    "round_count": [("hashed column", "20068542b3", "20078542b3")],
    "round_array": [("last shift of the hash", "2209420188", "2209420288")],
    "closed_plain": [("count step", "29030042017c2103", "29030042027c2103")],
}


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    source(folder)
    signature(folder, receipt)
    shapes()
    bodies(folder, receipt)
    subprocess.run(["node", TESTS / "type_index.mjs", folder], check=True)
    with ThreadPoolExecutor(3) as pool:
        for run in [pool.submit(reject_wasm, folder, receipt, cases, f"BACKEND.{goal}", isolated=True)
                    for goal, cases in CHANGES.items()]:
            run.result()


if __name__ == "__main__":
    path = Path(sys.argv[1])
    check(path if path.is_dir() else path.parent)
