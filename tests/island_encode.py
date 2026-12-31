"""Check both outcomes of the lifetime root encoder and its nested class scan."""
import json
from pathlib import Path
import sys

from changes import checked_rows, changed_steps, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from node_origins import source_literals
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome, rows
from trusted import capture


GLOBALS = -1000000000
ROOTS = ((0, 0, -1), (-1, 0, 1), (0, 0, -1), (0, 0, -1), (-1, 0, 1), (0, 1, -1))
MAX_BASE = ((1 << 63) - 1) // 3


def arguments(r, *, fid=1, gl=2, none=False, symbols=(2,), roots=ROOTS,
              frames=((0, 0), (100, 2)), typed=(), order=(3,)):
    def dword(x):
        return x % (1 << 32)

    return (table(*[(0,) * 5 + (flags,) for flags in symbols]),
            table(*[(dword(s), dword(f)) + (0,) * 11 + (dword(owner),) for s, f, owner in roots]),
            table(*[(0,) * 39 + (start, 0, base) for start, base in frames]),
            gl % (1 << 64), table(*[(dword(n),) for n in order]),
            fid % (1 << 64), r % (1 << 64), table(*[(n,) for n in typed]), wrap(str(none)))


def cases():
    # Allow missing and global roots without a table entry.
    yield arguments(-1, roots=(), symbols=(), frames=()), (0, False)
    yield arguments(-1, none=True, roots=()), (0, True)
    yield arguments(0, roots=()), (1, True)
    yield arguments(2, roots=()), (GLOBALS, True)
    yield arguments(3), (-4, True)
    yield arguments(5), (0, False)
    yield arguments(4), (0, False)
    yield arguments(4, typed=(4,)), (8, True)
    yield arguments(4, typed=(3, 4, 4)), (9, True)
    yield arguments(4, frames=((0, 0), (3, 2)), typed=(4,)), (3, True)
    yield arguments(4, frames=()), None
    # Neither a nonpositive frame nor a different owner calls the helper.
    yield arguments(4, fid=0, roots=ROOTS[:4] + ((-1, 0, 0),), frames=()), (0, False)
    yield arguments(4, fid=2, frames=()), (0, False)
    yield arguments(6), None
    # The global ordinal table is needed only for a valid symbol with S_GLOBAL.
    yield arguments(3, order=()), None
    yield arguments(3, order=(-1,)), (0, False)
    yield arguments(3, order=(9,)), (-10, True)
    yield arguments(3, order=(), symbols=()), (0, False)
    yield arguments(3, order=(), symbols=(1,)), (0, False)
    yield arguments(3, order=(), symbols=(0,)), (0, False)
    # The helper's bound includes the row count even on a direct hit.
    # Here 3 * class_base + 1 is exactly INT64_MAX.
    yield arguments(4, frames=((0, 0), (0, MAX_BASE)), typed=(4,)), (6, True)
    yield arguments(4, frames=((0, 0), (5, 1 << 62)), typed=(4,)), None
    yield arguments(4, frames=((0, 0), (0, 1 << 62))), None
    yield arguments(4, frames=((0, 0), (-(1 << 31), 1 << 30))), None
    yield arguments(4, frames=((0, 0), (100, 1 << 30)), typed=(4,)), None
    yield arguments(4, typed=(-1,) * 11 + (4, 4)), (19, True)


def outside_call():
    """The source returns a pair, but the helper's precondition fails."""
    # The class range short-circuits and the scan misses. Neither the
    # overflowing multiplication nor the overflowing addition is evaluated.
    yield arguments(4, frames=((0, 0), (5, 1 << 62))), (0, False)
    yield arguments(4, frames=((0, 0), (5, MAX_BASE))), (0, False)
    # The mathematical sum exceeds INT64_MAX by one even on a direct hit.
    yield arguments(4, frames=((0, 0), (0, MAX_BASE)), typed=(4, 4)), (6, True)
    # A negative product has a large unsigned word value in that sum.
    yield arguments(4, frames=((0, 0), (100, -1)), typed=(4,)), (0, False)
    yield arguments(4, frames=((0, 0), (100, -1)), typed=(2, 2, 2, 4)), (2, True)


def expected(answer):
    if answer is None:
        return wrap("Semantics_3a_Fault")
    n, ok = answer
    if n == GLOBALS:
        bits = rows(*(wrap(str(bool((n >> i) & 1))) for i in range(32)))
        value = wrap("Semantics_3a_Flags", bits)
    else:
        value = wrap("Semantics_3a_Word", n % (1 << 32))
    return wrap("Semantics_3a_Good", wrap("Semantics_3a_Pair", value, wrap("Semantics_3a_Bit", wrap(str(ok)))))


def results(book):
    """Only a Flag above a 32-bit pattern or an offset yields these pairs."""
    def wasm(name, *args):
        return wrap("Wasm_3a_" + name, *args)

    def check(want, *items):
        stack = wasm("EmptyStack")
        for item in reversed(items):
            stack = wasm("Push", item, stack)
        got = book.quote(book.invoke("Wasm_3a_result", (stack,)))
        assert got == book.quote(expected(want)), (want, got.pretty())

    def literal(width):
        bits = rows(*(wrap(str(bool((GLOBALS >> i) & 1))) for i in range(width)))
        return wasm("Pattern", bits)

    word = literal(32)
    for ok in (False, True):
        flag = wasm("Flag", wrap(str(ok)))
        check((GLOBALS, ok), flag, word)
        for width in (0, 1, 31, 33, 64):
            check(None, flag, literal(width))
        for value in (0, 1 << 32, (1 << 32) + 7, (1 << 64) - 1):
            check((value % (1 << 32), ok), flag, wasm("Offset", value))
        for item in (word, wasm("Offset", 1)):
            check(None, item, flag)
            check(None, flag, item, wasm("Small", 5))
            check(None, wasm("Small", 1), item)


def examples(book):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        results(book)
        count = 0
        for excluded, inputs in ((False, cases()), (True, outside_call())):
            for args, answer in inputs:
                count += 1
                allowed = answer is not None and not excluded
                entry = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(allowed))))
                for fn, guard, want in (("Requires_3a_entry", False, entry),
                                        ("Capture_3a_tree", False, expected(answer)),
                                        ("Capture_3a_tree", True, expected(answer if allowed else None))):
                    book.fuel, book.nodes = fuel, size
                    got = outcome(book, args, fn, guard=guard)
                    assert got == book.quote(want), (count, fn, guard, got.pretty(), answer)
    finally:
        book.fuel, book.nodes = fuel, size
        sys.setrecursionlimit(limit)
    print("Checked", count, "entries for life_isl_enc_root with and without the helper check")


def check_source(folder):
    ir, root, cap = checked_rows(folder)
    name = cap.evidence["function"]
    assert name == "life_isl_enc_root"
    assert cap.modules()["Capture.bend"] == (folder / "Capture.bend").read_text()
    caller, called = cap.evidence["functions"]
    helper = "life_isl_enc_cls_ord"
    assert called["loops"] == [{"limit": ["length", 3], "bound": ["length", 4], "loops": []}]
    assert capture.query_loops([caller, called]) == ([("callee", called["root"])],
                                                     {called["root"]: [(("rows", 7), [])]})
    source_literals(folder, cap, [
        (name, b"if r < 0 { return 0, allow_none; }\n    if r == 0 { return ", b"1", b"2"),
        (name, b"if ord < 0 { return 0, false; }\n        return (", b"2", b"3"),
        (name, b"if go < 0 { return 0, false; }\n        return (-", b"1", b"2"),
        (helper, b"if r >= classes && r < classes + ", b"3", b"4"),
        (helper, b"if typed_roots[ti] == r { return ", b"3", b"4"),
    ])
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (12, 18, 19)]
    edits += [(n, "flags", n["flags"] | (1 << 29)) for n in ir["nodes"].values() if n["kind"] == 22]
    assert len(edits) == 82
    reject_ir(ir, root, edits, general=True)
    reject_body_uses(folder, 48)


CHANGES = [
    ("treat zero as absent", "20034200590d00", "20034200550d00"),
    ("ignore allow_none", "200921070c010b", "200621070c010b"),
    ("return zero for the zero root", "520d00410121064101", "520d00410021064101"),
    ("invert globals equality", "290300510541000b", "290300520541000b"),
    ("shift the negative sentinel", "4180ec94a37c", "4181ec94a37c"),
    ("claim no global root", "4180ec94a37c210641012107", "4180ec94a37c210641002107"),
    ("consider frame zero a class frame", "20024200570d00", "20024200530d00"),
    ("invert class ownership", "ac2002520d00", "ac2002510d00"),
    ("skip the first class ordinal", "4202200b7ca7", "4203200b7ca7"),
    ("claim a missing class ordinal", "10c40c210b0240200b4200590d004100210641002107", "10c40c210b0240200b4200590d004100210641012107"),
    ("discard a root in frame zero", "280200410046047f", "280200410047047f"),
    ("include class zero among globals", "2802004100480541", "28020041004c0541"),
    ("exclude symbol zero", "28020041004e0541", "28020041004a0541"),
    ("reverse symbol bound", "42208853054100", "42208855054100"),
    ("read a different symbol flag", "290300420283420052", "290300420183420052"),
    ("shift a global ordinal", "427f200b7da7", "427e200b7da7"),
    ("add a global ordinal", "427f200b7da7", "427f200b7ca7"),
]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "calls", "execution", "compiled"} <= receipt["checks"].keys()
    assert "partial" not in receipt
    path = Path(__file__).resolve().parents[1] / "examples/slice_queries/class_ordinal/conditions.json"
    helper, = json.loads(path.read_bytes())
    assert receipt["contracts"]["calls"] == [{"index": 1, **helper}]
    check_source(folder)
    examples(ClosedBook((folder / "Proof.bendtt").read_text(), budget=6))
    reject_wasm(folder, receipt, CHANGES, goal="BACKEND.runs")
    changed_steps(folder, receipt, CHANGES, oracle="record_slices.mjs")
