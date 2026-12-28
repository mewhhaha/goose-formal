"""Both outputs of life_prep_ev, the two exclusive borrows, and their machine checks."""
import copy
import json
from pathlib import Path
import runpy
import sys
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from record_positions import reject, reject_legacy_slice
from step_entries import rows
from tools import extractor
from trusted import capture, kernel

ROOT = Path(__file__).resolve().parents[1]
MASK = (1 << 64) - 1


def readers(goosew):
    # A store can feed another slice read in the same arm. Keep the
    # shape small enough to exercise both readers on invalid signatures.
    program = """
struct Output { count: i64, bound: bool }
fn main() {}
fn mark(out: Output&, data: i64[:], x: i64) {
    if data.len > 0 {
        data[0] = x;
        out.count = data[0];
    } else {
        out.bound = true;
    }
}
fn remember(out: Output&, data: i64[:], x: i64) {
    data[0] = x;
    data[1] = data[0];
    out.count = data[1];
}
fn scalar_first(x: i64, out: Output&, data: i64[:]) {
    data[0] = x;
    out.count = x;
}
fn narrow(out: Output&, data: i32[:]) {
    data[0] = 4;
    out.count = 1;
}
fn extra(out: Output&, data: i64[:], more: i64[:]) {
    data[0] = more[0];
    out.count = 1;
}
fn no_record(data: i64[:]) {
    data[0] = 0;
}
fn no_store(out: Output&, data: i64[:]) {
    out.count = data.len;
}
fn only_slice(out: Output&, data: i64[:]) {
    data[0] = out.count;
}
"""
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "writes.goose"
        source.write_text(program)
        raw = subprocess.check_output([goosew, "--no-daemon", "--library", "-O2", "--check", "--dump-ir", source])
    ir = json.loads(raw)
    lookup = capture.Selector(ir)
    counts = {"mark": 1, "remember": 2}
    for name in (*counts, "scalar_first", "narrow", "extra", "no_record", "no_store", "only_slice"):
        root = lookup.select(name)["id"]
        result = subprocess.run([*extractor.command(len(raw)), name, str(root)], input=raw, capture_output=True)
        assert result.returncode == (0 if name in counts else 1), (name, result.stderr)
        try:
            cap = capture.capture_root(ir, root)
        except ValueError as exc:
            assert name not in counts, (name, exc)
        else:
            assert name in counts and cap.slice_write == 1
            body = cap.modules()["Capture.bend"]
            assert body.count("G.Revise{G.Name{1n}") == body.count("G.Column{G.Name{1n}") == counts[name]
            assert result.stdout.count(b"S.revise, v1,") == result.stdout.count(b"S.column, v1,") == counts[name]
    print("Both readers accepted two writable slices and rejected six unsupported forms")


def sources(folder):
    ir, root, original = checked_rows(folder)
    assert original.reading == "" and original.slice_write == 1
    nodes = ir["nodes"]
    record, words, tag, ident = original.evidence["functions"][0]["params"]
    assert tag == ident == 5
    mutable = ir["types"][words]
    index, = (n for n in nodes.values() if n["kind"] == 22)
    action, = (n for n in nodes.values() if n["kind"] == 36 and n["left"] == index["id"])
    base = nodes[index["left"]]
    packed = nodes[action["right"]]
    shift, mask = nodes[packed["left"]], nodes[packed["right"]]
    inc, = (n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 21)
    assert [n["integer"] for n in (action, shift, mask, packed)] == [36, 43, 49, 50]
    reject_ir(ir, root, [
        (ir["types"][record], "flags", 4), (mutable, "flags", 4), (mutable, "element", 9),
        (mutable, "size", 16), (mutable, "array_kind", 1), (mutable, "storage", 1),
        (mutable, "length_storage", 0), (base, "symbol", -1), (base, "type_id", 5),
        (base, "coerced_type", 5), (index, "type_id", 4), (index, "third", index["right"]),
        (index, "captures", root), (index, "coerced_type", 5), (action, "integer", 21),
        (action, "symbol", base["symbol"]), (packed, "integer", 49), (shift, "integer", 39),
        (mask, "integer", 50), (inc, "integer", 22),
        (nodes[shift["right"]], "integer", 31),
        (nodes[mask["right"]], "integer", (1 << 31) - 1),
        (nodes[inc["right"]], "integer", 2),
    ])
    reject_stale_source(folder, ir, root, original, [
        (packed, "left", shift["left"]), (packed, "right", mask["left"]),
        (action, "right", packed["left"]), (action, "right", packed["right"]), (action, "next", -1),
    ], reading="")


def borrows(folder, receipt, book):
    saved = receipt["assumptions"]
    replay = runpy.run_path(str(ROOT / "gooxedo"))
    reject_legacy_slice(receipt, replay["audit_archive"])
    verify = replay["audit_result_scope"]
    captured = capture.replay_rows(folder)
    verify(receipt, captured)
    for start in ("The exclusive record and the exclusive i64 slice", "The exclusive i64 slice is in linear memory"):
        line, = (s for s in saved if s.startswith(start))
        removed = [s for s in saved if s != line]
        reject("writable slice assumptions mismatch", lambda: verify({**receipt, "assumptions": removed}, captured))
    signature = receipt["signature"]
    target = receipt["wasm"]
    archived = json.loads((folder / "capture.json").read_bytes())
    name = receipt["function"]
    kernel.audit_inputs(book, signature, archived, name, target)
    for index in (None, True, 0, 2):
        altered = {**signature, "slice_write": index}
        reject("slice signature mismatch", lambda: kernel.audit_inputs(book, altered, archived, name, target))
    copy_of_rows = copy.deepcopy(archived)
    words = copy_of_rows["functions"][0]["params"][1]
    declared, = (t for t in copy_of_rows["components"] if t["id"] == words)
    declared["flags"] = 4
    reject("invalid integer slice layout",
           lambda: kernel.audit_inputs(book, signature, copy_of_rows, name, target))
    expr = (folder / "Capture.bend").read_text()
    head = archived["functions"][0]
    assert capture.slices_unchanged(head, expr)
    for old, new in (("G.Revise{G.Name{1n}", "G.Revise{G.Name{0n}"), ("G.Update{0n,", "G.Update{1n,")):
        assert old in expr
        assert not capture.slices_unchanged(head, expr.replace(old, new))


def sem(label, *args):
    return wrap("Semantics_3a_" + label, *args)


def table(xs):
    return rows(*(rows(x) for x in xs))


def cases(book):
    previous = sys.getrecursionlimit()
    fuel, nodes = book.fuel, book.nodes
    count = 0
    try:
        sys.setrecursionlimit(max(previous, 20_000))
        for flag in (False, True):
            for i, data in [(-1, []), (0, []), (0, [99]), (1, [99]), (1, [1, 2, 3]),
                            (2, [1, 2, 3]), (3, [1, 2, 3]), (-(1 << 63), [99]), ((1 << 63) - 1, [99])]:
                for tag, ident in [(-1, 0), (0, -1), (0x1234567887654321, 0x1122334455667788)]:
                    args = (i & MASK, wrap(str(flag)), table(data), tag & MASK, ident & MASK)
                    allowed = sem("Good", sem("Bit", wrap(str(i >= 0))))
                    result = sem("Fault")
                    if i >= 0:
                        after = data.copy()
                        if i < len(data):
                            after[i] = ((tag << 32) & MASK) | (ident & 0xffffffff)
                        overflow = flag or i >= len(data)
                        last = sem("Field", 8, sem("Bit", wrap(str(overflow))), sem("EmptyRecord"))
                        out = sem("Field", 7, sem("Word", i + int(i < len(data))), last)
                        result = sem("Good", sem("Pair", out, sem("Table", table(after))))
                    for root, expected in (("Requires_3a_entry", allowed), ("Capture_3a_tree", result)):
                        book.fuel, book.nodes = fuel, nodes
                        env = book.invoke("Capture_3a_inputs", args)
                        got = book.invoke("Goose_3a_eval", (book.invoke(root, ()), env, sem("Exact")))
                        assert book.quote(got) == book.quote(expected), (count, root)
                    count += 1
    finally:
        sys.setrecursionlimit(previous)
    print("Checked", count, "writable slice entries and results")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert set(receipt["claims"]) == {"post"}
    assert {"translation", "total", "satisfiable", "execution", "certified"} <= receipt["checks"].keys()
    sources(folder)
    text = (folder / "Proof.bendtt").read_text()
    borrows(folder, receipt, text)
    cases(ClosedBook(text))
    reject_wasm(folder, receipt, [
        ("signed test", "422088590d00", "422088550d00"),
        ("unsigned bound", "4220885a0440", "422088540440"),
        ("row stride", "a74103746a", "a74102746a"),
        ("high word", "2002422086", "2003422086"),
        ("low word", "200342ffffffff0f83", "200242ffffffff0f83"),
        ("count", "200442017c", "200442027c"),
        ("overflow", "41012107", "41002107"),
    ])
