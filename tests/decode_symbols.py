"""Cases for the watch cache's three local-symbol encodings."""
import json
import sys

from changes import checked_rows, changed_steps, reject_ir, reject_wasm
from closed_terms import ClosedBook
from node_origins import source_literals
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


I32 = (1 << 32) - 1
MASK = (1 << 64) - 1
CYCLE = object()


class SymbolBook(ClosedBook):
    """Cancel common successors in one step and evaluate the exported base case."""
    def invoke(self, fn, args):
        if fn == "Semantics_3a_difference":
            # The bit patterns of two negative i64 numbers can both be near
            # 2^64. Each successor pair reduces to the two predecessors.
            width, x, y = args
            a, b = self.number(x), self.number(y)
            common = min(a, b)
            args = width, a - common, b - common
        return super().invoke(fn, args)


def cases():
    def ints(values):
        return table(*[(n & I32,) for n in values])

    def node(first=-1, following=-1):
        return 0, 0, 0, 0, first & I32, 0, following & I32

    def entry(enc=(), *, start=0, count=None, fn=0, bases=(0,), counts=(2,), expected=2,
              nodes=(node(1), node(-1, 2), node()), symbols=3):
        if count is None:
            count = len(enc) - start
        return (ints(bases), ints(counts), table(*nodes), table(*[()] * symbols),
                fn & MASK, ints(enc), start & MASK, count & MASK, expected & MASK)

    # Validate each read only when the earlier branch reaches it.
    for fn in (-1, 0, 1, (1 << 63) - 1):
        yield entry(fn=fn, bases=(), counts=(), nodes=()), False
    yield entry(fn=1, counts=(), nodes=()), False
    for bases in ((0,), (-1,)):
        yield entry(bases=bases, counts=(), nodes=()), None
    yield entry(bases=(-1,), nodes=()), False
    yield entry(expected=3, nodes=()), False
    yield entry(expected=(1 << 32) + 2, nodes=()), False
    yield entry(nodes=()), None
    yield entry(nodes=(node(1),)), None
    yield entry(nodes=(node(0, 1),)), None  # All rows visited before a dangling link.
    yield entry(nodes=(node(1), node(-1, 2))), None
    yield entry(nodes=(node(0, 0),)), CYCLE
    yield entry(nodes=(node(1), node(-1, 2), node(-1, 1))), CYCLE
    yield entry(nodes=(node(-1, 0),)), True
    yield entry(nodes=(node(0, -1),)), True
    yield entry(start=-1, count=0), True
    yield entry(start=1 << 62, count=-1), True
    yield entry(start=-1, count=1), None
    yield entry(start=0, count=1), None
    yield entry((0,), count=2), None
    # Ordinary symbols, locals and formal parameters have separate upper bounds.
    for value, valid in ((0, True), (2, True), (3, False), ((1 << 31) - 1, False),
                         (-1, True), (-2, True), (-3, False), (-999999, False),
                         (-1000000, True), (-1000001, True), (-1000002, False), (-(1 << 31), False)):
        yield entry((value,)), valid
    yield entry((0,), symbols=0), False
    yield entry((-1,), counts=(0,), expected=0), False
    for code, valid in ((-1, False), (0, True), (-1000000, True)):
        yield entry((code,), counts=(-1,), expected=-1), valid
    yield entry((-999999,), counts=(999999,), expected=999999), True
    yield entry((-1000000,), nodes=(node(),)), False
    yield entry((-1000000,), nodes=(node(0, -1),)), True
    yield entry((-1000001,), nodes=(node(0, -1),)), False
    yield entry((123, 2, -2, -1000001, 42), start=1, count=3), True
    yield entry((123, 2, -2, -1000001, 42), start=1, count=4), False
    yield entry((2,), fn=1, bases=(-1, 8), counts=(0, 2)), True
    # An invalid symbol ends the scan without reading the next element.
    for value in (3, -3, -1000002):
        yield entry((value,), count=(1 << 63) - 1), False


def examples(book):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for count, (args, answer) in enumerate(cases(), 1):
            entry = None if answer is CYCLE else answer is not None
            for fn, want in (("Requires_3a_entry", entry), ("Capture_3a_tree", answer)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn)
                expected = wrap("Semantics_3a_Fault")
                if type(want) is bool:
                    expected = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(want))))
                assert got == book.quote(expected), (count, fn, got.pretty(), want)
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", count, "entries and lookups for life_watch_can_decode_lsyms")


def check_source(folder):
    ir, root, cap = checked_rows(folder)
    name = cap.evidence["function"]
    assert name == "life_watch_can_decode_lsyms"
    assert cap.modules()["Capture.bend"] == (folder / "Capture.bend").read_text()
    source_literals(folder, cap, [
        (name, b"let scount = watch_fn_sym_count[fn_node] as i64;\n    if sbase < ", b"0", b"1"),
        (name, b"while formal >= 0 { nformals += ", b"1", b"2"),
        (name, b"else if e <= -", b"1000000", b"1000001"),
        (name, b"else if e <= -1000000 {\n            if (-", b"1000000", b"1000001"),
        (name, b"if (-1000000 - e) >= nformals { return false; }\n        } else {\n            if (-", b"1", b"2"),
    ])
    # Include both copies of the large literal and each checked negation
    # as well as binary operators and array indices.
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values()
             if n["kind"] in (12, 18, 19, 22)]
    assert len(edits) == 42
    reject_ir(ir, root, edits, general=cap.evidence.get("general", False))


CHANGES = [
    ("skip function zero", "2001420053047f", "2001420057047f"),
    ("skip base zero", "200a4200530d00", "200a4200570d00"),
    ("reverse the local count check", "200b200551", "200b200552"),
    ("count each formal twice", "200a42017c210a", "200a42027c210a"),
    ("accept the first missing symbol", "42208859450d00", "42208855450d00"),
    ("use the first formal as a local", "42c0fb42550d00", "42c0fb42590d00"),
    ("shift the formal index", "42c0fb42200f7d", "42c1fb42200f7d"),
    ("include the first missing formal", "7d200a530d00", "7d200a570d00"),
    ("shift the local index", "427f200f7d", "427e200f7d"),
    ("include the first missing local", "7d200b530d00", "7d200b570d00"),
]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "execution", "compiled"} <= receipt["checks"].keys()
    assert "partial" not in receipt
    check_source(folder)
    examples(SymbolBook((folder / "Proof.bendtt").read_text()))
    # This equality connects the actual body to the one run by the loop
    # proof, with its low literal group behind the slice-length identity.
    reject_wasm(folder, receipt, CHANGES, goal="BACKEND.initial_code_same")
    changed_steps(folder, receipt, CHANGES)
