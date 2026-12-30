"""Check the read table rebuild and reject uses of a borrow after a write."""
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

from trusted import capture
from changes import checked_rows, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from rehash_results import full, reject_result
from stack_scan import table
from step_entries import outcome

ROOT = Path(__file__).resolve().parents[1]
HEADER = """struct Row { key: i32, next: i32 }
root struct State { reads: Row[>..] = [], heads: i32[>..] = [] }
fn main() {}
"""
BODY = """
fn rebuild(s: State&) {
    var count: i64 = 2;
    while 2 * count <= s.reads.len { count <<= 1; }
    s.heads.clear();
    s.heads.resize(count, -1);
    for i in 0..s.reads.len {
        let r: const Row& = s.reads[i];
        let pos = r.key as i64;
        s.reads[i].next = s.heads[pos];
        s.heads[pos] = i as i32;
    }
}
"""


def readers():
    borrow = "a row is borrowed beside a record that changes"
    bound = "expected a loop that moves through a table"
    cases = {
        "rebuild": (BODY, None),
        "mutable": (BODY.replace("let pos", "var pos"), borrow),
        "float": (BODY.replace("let pos = r.key as i64;", "let key = r.key as f32; let pos = key as i64;"), borrow),
        "after": (BODY.replace("i as i32", "r.next"), borrow),
        "nested": (BODY.replace("i as i32;", "i as i32; if i > 0 { s.heads[pos] = r.next; }"), borrow),
        "earlier": (BODY.replace("let pos", "s.reads[i].next = 0; let pos"), borrow),
        "factor": (BODY.replace("2 * count", "3 * count"), bound),
        "step": (BODY.replace("<<= 1", "<<= 2"), bound),
        "size": (BODY.replace("<= s.reads.len", "<= 30"), bound),
    }
    check_cases(HEADER, cases)
    print("Both readers rejected", len(cases) - 1, "changes to the sizing loop or row borrow")
    separate_rows()


def separate_rows():
    """The row stays put when the cursor of another record advances."""
    header = """struct Row { key: i64 }
root struct Source { rows: Row[>..]& }
root struct Cursor { at: i64, found: i64, rows: Row[>..]& }
fn main() {}
"""
    body = """
fn rebuild(s: Source&, c: Cursor&) -> i64 {
    while c.at < s.rows.len {
        let r: const Row& = s.rows[c.at];
        c.at += 1;
        c.found = r.key;
    }
    return c.found;
}
"""
    wrong = "a row is borrowed beside a record that changes"
    scan = body.replace("while c.at < s.rows.len", "for i in 0..s.rows.len").replace("s.rows[c.at]", "s.rows[i]")
    clear = scan.replace("c.at += 1;", "c.rows.clear(); c.at += 1;")
    check_cases(header, {
        "first": (body, None),
        "second": (body.replace("s: Source&, c: Cursor&", "c: Cursor&, s: const Source&"), None),
        "same": (body.replace("s: Source&, ", "").replace("s.rows", "c.rows"), wrong),
        "another": (body.replace("s.rows[c.at]", "c.rows[c.at]"), wrong),
        "stored": (body.replace("c.at += 1;", "c.rows[c.at].key = 1; c.at += 1;"), None),
        "separate": (clear, None),
        "moved": (clear.replace("s: Source&, ", "").replace("s.rows", "c.rows"),
                  "a row is borrowed from a table that changes"),
    })


def check_cases(header, cases):
    cli = runpy.run_path(str(ROOT / "gooxedo"))
    compiler, _ = cli["compiler"]()
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "rehash.goose"
        path.write_text(header + "".join(body.replace("rebuild", name) for name, (body, _) in cases.items()))
        _, _, data = cli["checked_ir"](compiler, path, None, True)
    ir = json.loads(data)
    command, lookup = cli["extractor"].command(len(data)), capture.Selector(ir)
    for name, (_, why) in cases.items():
        root = lookup.select(name, None, 0)["id"]
        result = subprocess.run([*command, name, "=" + str(root)], input=data, capture_output=True)
        assert (result.returncode == 0) == (why is None), (name, result.stderr)
        try:
            capture.project_root(ir, root, steps=True)
        except ValueError as exc:
            assert why and why in str(exc), (name, exc)
        else:
            assert why is None, name


def controls(folder, target):
    """No changed operation may borrow the fill loop or leave the read stale."""
    from trusted import kernel
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    entry = original.evidence["functions"][0]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    test = nodes[loop["left"]]
    mul = nodes[test["left"]]
    shift = nodes[nodes[loop["right"]]["first"]]
    scan, = (n for n in nodes.values() if n["kind"] == 29)
    borrow = nodes[nodes[scan["right"]]["first"]]
    index = nodes[borrow["next"]]
    first = nodes[index["next"]]
    last = nodes[first["next"]]
    resize = nodes[nodes[loop["next"]]["next"]]
    length = nodes[nodes[resize["first"]]["next"]]
    fill = nodes[length["next"]]
    reject_ir(ir, root, [
        (test, "integer", 39), (mul, "integer", 21), (nodes[mul["left"]], "integer", 3),
        (shift, "integer", 46), (nodes[shift["right"]], "integer", 2),
        (borrow, "flags", borrow["flags"] | 1), (index, "flags", index["flags"] | 1),
        (first, "integer", 38), (last, "integer", 38), (nodes[fill["left"]], "integer", 2),
    ])
    loops = entry["loops"]
    scan_limit = {"limit": ["rows", 0, 17], "loops": []}
    assert loops == [scan_limit, {"fill": 37}, scan_limit]
    groups = [(0, kernel.projected_fields(original.evidence, original.projected))]

    def audit(items):
        changed = {**entry, "loops": items}
        evidence = {**original.evidence, "functions": [changed, *original.evidence["functions"][1:]]}
        capture.query_loops(evidence["functions"])
        kernel.audit_procedure(evidence, changed, changed["emission"], groups, target)

    audit(loops)
    first, fill, last = loops
    for altered in ([first, last], [first, fill, fill, last], [first, last, fill], [fill, first, last],
                    [first, {"fill": 17}, last], [first, {"fill": 37.0}, last],
                    [{**first, "loops": [fill]}, last]):
        try:
            audit(altered)
        except ValueError as exc:
            assert "fill" in str(exc), exc
        else:
            raise AssertionError(f"accepted a changed fill position or field: {altered}")


MUTATIONS = [
    ("initial count", "4280082102", "4281082102"),
    ("doubling comparison", "42208857450d01", "42208853450d01"),
    ("shift", "20024201862102", "20024202862102"),
    ("clear length", "4100210b200a200b360204", "4101210b200a200b360204"),
    ("fill value", "427fa7210b", "427ea7210b"),
    ("fill index", "20102012410274", "20102012410374"),
    ("scan end", "20032004590d01", "20032004550d01"),
    ("bucket hash", "2006421d8885", "2006421e8885"),
    ("next field", "411110fd17410c6a", "411110fd1741086a"),
    ("new head", "2005a7210b200a", "2006a7210b200a"),
    ("increment", "200342017c2103", "200342027c2103"),
]


def examples(book):
    # A full answer includes 1,024 new heads. Use a short chain at each end.
    mask = (1 << 64) - 1
    empty = (1 << 32) - 1
    enabled = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap("True")))
    disabled = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap("False")))
    policy = wrap("Semantics_3a_Exact")

    def word(i):
        return wrap("Semantics_3a_Good", wrap("Semantics_3a_Word", i & mask))

    # Substitute a scalar length at the signed i32 boundary without allocating
    # a two-billion-row input. Check the actual parameter and right operand.
    entry = book.quote(book.invoke("Requires_3a_entry", ()))
    assert entry == book.quote(wrap("Goose_3a_Binary", wrap("Semantics_3a_Lt"),
        wrap("Goose_3a_Length", wrap("Goose_3a_Member", 0, 17)), wrap("Goose_3a_Power", 31)))
    for n, want in [(0, enabled), ((1 << 31) - 1, enabled), (1 << 31, disabled), (1 << 32, disabled)]:
        got = book.invoke("Semantics_3a_binary", (wrap("Semantics_3a_Lt"), policy, word(n),
                                                   book.invoke("Semantics_3a_power", (31,))))
        assert book.quote(got) == book.quote(want), n

    # A zero or negative count must still reject an attempted bucket call.
    rules = book.invoke("Requires_3a_rules", ())
    frame = wrap("Goose_3a_Block", wrap("Goose_3a_Integer", 73))
    guard = book.invoke("Contracts_3a_guard", (rules, 1, frame))
    for n in (0, -1, 1, 1024, 1 << 31):
        env = wrap("Goose_3a_Bind", 11, word(n), wrap("Goose_3a_EmptyEnv"))
        got = book.invoke("Goose_3a_eval", (guard, env, policy))
        assert book.quote(got) == book.quote(word(73) if n > 0 else wrap("Semantics_3a_Fault")), n

    zero = (0, 0, 0, 47, 1)
    last = (998, 7, (-9) & empty, 53, 0)
    cases = [([], []), ([zero, zero], [(99,), (29,)]), ([last, zero, last], [(7,), (999,)])]
    fuel, nodes, limit = book.fuel, book.nodes, sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for rows, old in cases:
            args = table(*rows), table(*old)
            assert outcome(book, args, "Requires_3a_entry") == book.quote(enabled)
            links, heads = [], [(empty,)] * 1024
            for i, row in enumerate(rows):
                slot = 0 if row == zero else 1023
                links.append((*row[:3], *heads[slot], row[4]))
                heads[slot] = (i,)
            following = wrap("Semantics_3a_Field", 37, wrap("Semantics_3a_Table", table(*heads)),
                             wrap("Semantics_3a_EmptyRecord"))
            result = wrap("Semantics_3a_Field", 17, wrap("Semantics_3a_Table", table(*links)), following)
            want = book.quote(wrap("Semantics_3a_Good", result))
            for fn in ("Model.run", "Capture.tree", "guarded"):
                book.fuel, book.nodes = fuel, nodes
                if fn == "Model.run":
                    got = book.quote(book.invoke("Model_3a_run", args))
                else:
                    got = outcome(book, args, "Capture_3a_tree", guard=fn == "guarded")
                assert got == want, (rows, old, fn)
    finally:
        sys.setrecursionlimit(limit)
    print("Checked read rehash bounds, bucket calls and full rebuilt tables")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    full(receipt)
    assert "calls" in receipt["checks"]
    examples(ClosedBook((folder / "Proof.bendtt").read_text(), budget=4))
    shifts()
    readers()
    controls(folder, receipt["wasm"])
    reject_body_uses(folder, 41)
    reject_result(folder, "ReadBuckets_3a_saved", "ReadBuckets_3a_Trace", [
        ("prior head", "ReadBuckets_3a_first x2 x6", "ReadBuckets_3a_first x2 x4"),
        ("bucket head", "Semantics_3a_replaced x2 x6 (.Zero, ()) x4",
         "Semantics_3a_replaced x2 x6 (.Zero, ()) x6"),
        ("link bound", "Nat.is__lt x6 x3", "Nat.is__lt x6 x4"),
    ])
    # The proof executes the initial instructions and exposes the first
    # loop with a symbolic budget, including the rest of the machine code.
    reject_wasm(folder, receipt, MUTATIONS, "BACKEND.runs_started")


SHIFT = """
import Base
import ./Bits.bend as B
import ./Wasm.bend as W

def set(x: Nat, k: Nat) -> W.Flow:
  W.held_ordinary(W.Set{2n}, W.Push{W.shl64(W.Long{x},k),W.EmptyStack{}},
    W.BaseLocals{},W.Plain{W.Saved{}},0n,0n)
def saved(v: W.Slot) -> W.Flow:
  W.Run{W.SetAt{2n,v,W.BaseLocals{}},W.EmptyStack{},W.Plain{W.Saved{}}}

# Every x, including x >= 2^64. Only the low 63 bits survive a doubling.
def wrapping(+x: Nat) ->
  {set(x,1n) == saved(W.Long{B.shift(1n,B.low(63n,x))}) : W.Flow}:
  %B.low_shift(1n,63n,x) : {set(x,1n) == saved(W.Long{_}) : W.Flow}
  {==}

def other_shift(+x: Nat) -> {set(x,2n) == saved(W.Shifted64{x,2n}) : W.Flow}:
  {==}
def high_half(+x: Nat) -> {set(x,32n) == saved(W.Shifted64{x,32n}) : W.Flow}:
  {==}

def packed(n: Nat) -> W.Flow:
  W.held_ordinary(W.Or64{}, W.Push{W.shl64(W.Long{3n},n),W.Push{W.SliceBase{7n},W.EmptyStack{}}},
    W.BaseLocals{},W.Plain{W.Saved{}},0n,0n)
def pointer() ->
  {packed(32n) == W.Fork{True{},W.Run{W.BaseLocals{},W.Push{W.FrameView{7n,3n},W.EmptyStack{}},W.Plain{W.Saved{}}},W.Trap{}} : W.Flow}:
  {==}
def wrong_pointer() -> {packed(1n) == W.Trap{} : W.Flow}:
  {==}
"""


def shifts():
    with tempfile.TemporaryDirectory() as work:
        for lib in (ROOT / "src").glob("*.bend"):
            (Path(work) / lib.name).symlink_to(lib)
        (Path(work) / "Shifts.bend").write_text(SHIFT)
        subprocess.run(["bend", "Shifts.bend", "--verdict"], cwd=work, check=True)
