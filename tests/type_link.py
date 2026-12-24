"""Exercise the ordered insertion of type_link and reject changed bodies."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir, reject_wasm, tell_apart
from trusted import kernel
from trusted.capture import capture_root

TESTS = Path(__file__).resolve().parent


def source(folder):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    keep = nodes[nodes[loop["right"]]["first"]]
    step = nodes[keep["next"]]
    previous, at = nodes[keep["left"]], nodes[keep["right"]]
    test = nodes[loop["left"]]
    sign, order = nodes[test["left"]], nodes[test["right"]]
    member = nodes[step["right"]]
    index = nodes[member["left"]]
    starts = {n["symbol"]: n for n in nodes.values() if n["kind"] == 10}
    stores = [n for n in nodes.values() if n["kind"] == 36 and nodes[n["left"]]["kind"] == 21]
    table = nodes[index["left"]]
    other = next(n for n in nodes.values() if n["kind"] == 18 and n["type_id"] == nodes[nodes[
        nodes[starts[at["symbol"]]["right"]]["left"]]["left"]]["type_id"])
    reject_ir(ir, root, [
        # Both cursors are mutable i64 locals.
        (starts[previous["symbol"]], "flags", 256), (starts[at["symbol"]], "flags", 256),
        (starts[previous["symbol"]], "type_id", 4),
        # The test keeps the sign check in front of the order.
        (test, "integer", 53), (sign, "integer", 41), (order, "integer", 40),
        # The previous row is the cursor before it follows its link.
        (keep, "integer", 38), (keep, "next", -1), (step, "integer", 38),
        (step, "next", keep["id"]), (nodes[step["left"]], "symbol", previous["symbol"]),
        (index, "left", other["id"]), (table, "type_id", 5),
        (loop, "kind", 29),
        *((store, "integer", 38) for store in stores),
        # The token of a column must agree with its symbol.
        *((nodes[store["left"]], "symbol", at["symbol"]) for store in stores),
    ])
    # The rule for one statement at a time reads other tests and links too.
    tell_apart(ir, root, body, [
        (test, "left", order["id"]), (sign, "right", order["right"]), (nodes[order["left"]], "symbol", previous["symbol"]),
        (keep, "right", order["right"]), (nodes[index["right"]], "symbol", previous["symbol"]),
    ])
    # A changed value is a legal program with another tree.
    tree = body.modules()["Capture.bend"]
    assert len(stores) == 8
    # A node has one place in a tree, so the change needs a literal of its own.
    zero = max(nodes) + 1
    nodes[zero] = {**nodes[sign["right"]], "id": zero}
    for node in (starts[at["symbol"]], *stores):
        node["right"], prior = zero, node["right"]
        assert capture_root(ir, root).modules()["Capture.bend"] != tree
        node["right"] = prior
    assert capture_root(ir, root).modules()["Capture.bend"] == tree


def signature(folder, receipt):
    """The kernel derives the written tables again from the archived rows."""
    raw = (folder / "capture.json").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()

    def audit(change=None):
        cap, sig = json.loads(raw), json.loads(json.dumps(receipt["signature"]))
        target = json.loads(json.dumps(receipt["wasm"]))
        if change:
            change(cap["functions"][0], sig)
        kernel.audit_inputs(proof, sig, cap, receipt["function"], target)

    def name(value):
        def change(function, sig):
            function["rewrites"] = sig["rewrites"] = value
        return change

    def table(function, i):
        return function["projected"]["observed"][i]["table"]

    audit()
    changes = [
        ("no written tables", lambda f, s: (f.pop("rewrites"), s.pop("rewrites"))),
        ("tables missing from the receipt", lambda f, s: s.pop("rewrites")),
        ("tables missing from the capture", lambda f, s: f.pop("rewrites")),
        ("one table", name([16])), ("reversed tables", name([17, 16])), ("repeated table", name([16, 16, 17])),
        ("another table", name([15, 16])), ("a third table", name([16, 17, 18])), ("Boolean table", name([True, 17])),
        ("negative table", name([-60, 17])), ("a slice as well", lambda f, s: f.update(revision=17)),
        ("read-only buckets", lambda f, s: table(f, 0).pop("revise")),
        ("read-only links", lambda f, s: table(f, 1).pop("revise")),
        ("growing links", lambda f, s: table(f, 1).update(append=True)),
        ("wrong stride", lambda f, s: table(f, 0).update(stride=24)),
        ("a result", lambda f, s: f.update(results=[5])),
    ]
    for label, change in changes:
        try:
            audit(change)
        except (ValueError, IndexError):
            pass
        else:
            raise AssertionError(f"accepted {label}")
    print("Rejected", len(changes), "changes to the written tables")


SMALL = """struct Row { next: i64, hash: i64 }
struct State { rows: Row[>..]&, own: Row[>..]&, small: i64[>..]&, n: i64 }
fn twice(x: i64) -> i64 { return x + x; }
fn both(s: State&, x: i64) { s.rows[x].next = x; s.own[x].next = x; }
"""
FIND = """s.rows[x].next = -1; var last = -1; var at = s.own[x].next;
while at >= 0 && at < x { last = at; at = s.rows[at].next; }
"""
# What one round of the search does, in the order of its assignments.
NEXT = "S.apply(~S.column, S.member(v0, 0n), S.apply(~S.pair, v3, S.word(0n)))"
AGAIN = "loop0_0(n, v0, v1, v2, v3)"
WITHIN = "S.binary(S.And{}, S.Exact{}, S.binary(S.SignedGe{}, S.Exact{}, v3, S.word(0n)), S.binary(S.SignedLt{}, S.Exact{}, v3, v1))"


def stored(table, value):
    return (f"S.update(S.apply(~S.revise, S.member(v0, {table}n), S.apply(~S.pair, v1, S.apply(~S.pair, S.word(0n), {value}))), "
            f"v0, {table}n)")


BOTH = f"S.chain({stored(0, 'v1')}, +v0 => S.chain({stored(1, 'v1')}, +v0 => "
# The loop leaves both cursors, and the store behind it reads the last one.
CURSORS = "S.apply(~S.pair, v2, v3)"
LAST = f"S.chain({stored(1, 'v2')}, +v0 => v0)"
SHAPES = [
    ("s.rows[x].next = x; s.own[x].next = x;", "", ""),
    (FIND + "s.rows[x].next = at; if last < 0 { s.own[x].next = x; } else { s.rows[last].next = x; }", "", ""),
    # The general rule for writers of one record reads the statements in
    # their order. A scalar field, a growing table, a result or a call may
    # stand beside the tables.
    ("s.rows[x].next = x; s.own[x].next = x; s.n = x;", "", ""),
    ("s.rows[x].next = x; s.own[x].next = x; s.small.push(x);", "",
     BOTH + "S.chain(S.update(S.apply(~S.push_row, S.member(v0, 2n), R.cons(v1, R.empty())), v0, 2n), +v0 => v0)))"),
    ("s.rows[x].next = x; s.own[x].next = x; return x;", " -> i64", BOTH + "S.apply(~S.pair, v1, v0)))"),
    ("s.n = x; both(s, x);", "", "S.chain(S.update(v1, v0, 3n), +v0 => S.chain(fn34(v0, v1), +v0 => v0))"),
    ("s.rows[x].next = twice(x); s.own[x].next = x;", "",
     f"S.chain({stored(0, 'fn24(v1)')}, +v0 => S.chain({stored(1, 'v1')}, +v0 => v0))"),
    # Other loops over a chain do not have the meaning of the search. Each
    # keeps its own test, its own assignments and its own final store.
    (FIND.replace("s.own[x].next", "0") + "s.rows[x].next = at;", "",
     (f"S.choose({WITHIN}, S.bind(v3, +v2 => S.bind({NEXT}, +v3 => {AGAIN})), {CURSORS})", f"S.chain({stored(0, 'v3')}, +v0 => v0)")),
    (FIND.replace("last = at; at = s.rows[at].next;", "at = s.rows[at].next; last = at;")
     + "s.own[x].next = last;", "",
     (f"S.choose({WITHIN}, S.bind({NEXT}, +v3 => S.bind(v3, +v2 => {AGAIN})), {CURSORS})", LAST)),
    (FIND.replace("last = at;", "last = x;") + "s.own[x].next = last;", "",
     (f"S.choose({WITHIN}, S.bind(v1, +v2 => S.bind({NEXT}, +v3 => {AGAIN})), {CURSORS})", LAST)),
    (FIND.replace("at >= 0 && ", "") + "s.own[x].next = last;", "",
     (f"S.choose(S.binary(S.SignedLt{{}}, S.Exact{{}}, v3, v1), S.bind(v3, +v2 => S.bind({NEXT}, +v3 => {AGAIN})), {CURSORS})", LAST)),
    (FIND.replace("at < x", "at <= x") + "s.own[x].next = last;", "",
     (f"S.choose({WITHIN.replace('SignedLt', 'SignedLe')}, S.bind(v3, +v2 => S.bind({NEXT}, +v3 => {AGAIN})), {CURSORS})", LAST)),
]


def shapes():
    """Changed updates and searches keep their own meaning."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "shapes.goose"
        for body, result, model in SHAPES:
            path.write_text(f"{SMALL}fn edit(s: State&, x: i64){result} {{ {body} }}\n")
            run = subprocess.run([TESTS.parent / "gooxedo", "model", "--library", path, "edit"],
                                 capture_output=True, text=True)
            if run.returncode or any(part not in run.stdout for part in ([model] if isinstance(model, str) else model)):
                raise AssertionError(f"{body}: {run.stdout}{run.stderr[-600:]}")
    print("Read", sum(bool(model) for *_, model in SHAPES), "changed table updates in their own order")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    source(folder)
    signature(folder, receipt)
    shapes()
    subprocess.run(["node", TESTS / "type_link.mjs", folder], check=True)
    reject_wasm(folder, receipt, [
        ("bucket mask", "42208842017d83", "42208842007d83"),
        ("hash column", "2001a74104746a411010fd1741086a", "2001a74104746a411010fd1741006a"),
        ("end of the chain", "2102427f2104200241", "210242002104200241"),
        ("first row test", "2104024020044200590d", "21040240200442005a0d"),
        ("last row test", "024020042001590d", "0240200420015a0d"),
        ("no previous row", "0b427f2104200041f6", "0b42002104200041f6"),
    ], isolated=True)
    reject_wasm(folder, receipt, [
        ("sign of the cursor", "20054200530d01", "20054200570d01"),
        ("order of the cursor", "20052001590d01", "20052001550d01"),
        ("table of the loop", "21042000" "41f60210fd1741c8006a", "21042000" "41f60210fd1741c4006a"),
    ], "loop", isolated=True)
    reject_wasm(folder, receipt, [
        ("row behind the gap", "2002410810fd17200537030002", "2002410810fd17200437030002"),
        ("previous row", "2003a72004a74104746a411010fd17", "2003a72001a74104746a411010fd17"),
    ], "left", isolated=True)


if __name__ == "__main__":
    path = Path(sys.argv[1])
    check(path if path.is_dir() else path.parent)
