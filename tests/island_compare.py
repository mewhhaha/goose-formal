"""Ordinal, hash, and byte comparisons used by the lifetime island sort."""
import json
import sys

from changes import checked_rows, changed_steps, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from node_origins import source_literals
from proof_terms import wrap
from stack_scan import seq, table
from step_entries import outcome
from trusted import kernel


HIGH = 1 << 63
LOW = -(1 << 31)
TOP = (1 << 31) - 1
OVERFLOW = object()


def pair(h0=(5, 5), h1=(3, 3), *, fns=(0, 1), nodes=(0, 1), symbols=(0, 1),
         tokens=((0, 2), (2, 4)), text=b"abab", a=0, b=1):
    def column(xs):
        return table(*[(x,) for x in xs])

    return (seq(text), table(*[(0, x % (1 << 32), y % (1 << 32)) for x, y in tokens]),
            table(*[(0,) * 11 + (x % (1 << 32),) for x in nodes]), column(symbols),
            column(h0), column(h1), column(fns), a % (1 << 64), b % (1 << 64))


def cases():
    # The caller supplies slice positions. Unequal primary hashes can decide
    # the order before any read of the second hash table.
    for i in (-1, 2, HIGH):
        yield pair(a=i), None
        yield pair(b=i), None
    yield pair((0, 1), (), fns=(), nodes=(), symbols=(), tokens=(), text=b"", a=1, b=0), 1
    yield pair((0, HIGH), (), fns=()), -1
    yield pair((HIGH, 0), (), fns=()), 1
    yield pair(h1=(1,)), None
    yield pair(h1=(HIGH - 1, HIGH), fns=()), -1
    yield pair(h1=(HIGH, HIGH - 1), fns=()), 1
    yield pair(h1=(0, HIGH), tokens=((LOW, 0), (TOP, -2))), -1
    yield pair(fns=(1,)), None
    yield pair(fns=(2, 1)), None
    yield pair(fns=(0, -1)), None
    yield pair(nodes=(LOW, -1), symbols=(), tokens=()), 0
    yield pair(nodes=(LOW, 0), symbols=(), tokens=()), None
    yield pair(nodes=(0, -1), symbols=(), tokens=()), None
    yield pair(nodes=(LOW, 0), symbols=(HIGH - 1,), tokens=()), -1
    yield pair(nodes=(0, LOW), symbols=(HIGH - 1,), tokens=()), 1
    yield pair(symbols=(-1, -HIGH), tokens=()), 0
    yield pair(symbols=(0, -1), tokens=()), 1
    yield pair(symbols=(-1, 0), tokens=()), -1
    yield pair(symbols=(-1, 0), tokens=((LOW, 0),)), -1
    yield pair(symbols=(0, 1), tokens=((0, 2),)), None
    yield pair(symbols=(1 << 32, 1)), None
    # Both i32 subtractions are evaluated even if the shorter range is empty.
    for bad in ((LOW, 0), (TOP, -2)):
        yield pair(tokens=(bad, (0, 0))), OVERFLOW
        yield pair(tokens=((0, 0), bad)), OVERFLOW
    # Both signed endpoints are valid. A negative length skips all reads.
    yield pair(tokens=((0, LOW), (1, LOW + 1)), text=b""), 0
    yield pair(tokens=((0, 1), (1, LOW + 1)), text=b""), 1
    # With a positive maximum length, the first unequal byte still suffices.
    yield pair(tokens=((0, TOP), (1, TOP)), text=b"ab"), -1
    yield pair(tokens=((0, TOP), (1, TOP)), text=b"aa"), None
    yield pair(tokens=((1, 0), (0, 0)), text=b""), -1
    yield pair(tokens=((3, 3), (10, 4)), text=b""), 1
    yield pair(tokens=((4, 4), (6, 6)), text=b""), 0
    yield pair(tokens=((9, 9), (3, 3)), text=b""), 0
    yield pair(tokens=((7, 7), (0, 1)), text=b""), -1
    yield pair(tokens=((0, 1), (7, 7)), text=b""), 1
    yield pair(tokens=((-1, 0), (0, 1))), None
    yield pair(tokens=((0, 1), (-1, 0))), None
    yield pair(tokens=((0, 3), (1, 4)), text=b"\x80\x7f"), 1
    yield pair(tokens=((0, 3), (1, 4)), text=b"aa"), None
    yield pair(tokens=((0, 1), (2, 9)), text=b"aba"), -1
    yield pair(tokens=((0, 3), (3, 4)), text=b"abaa"), 1
    yield pair(text=b"a\0ab"), -1
    yield pair(text=b"a\0ab", fns=(1, 0)), 1
    yield pair(), 0
    yield pair(text=b"ab", a=0, b=0), 0
    yield pair(text=b"aba"), None


def examples(book):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for count, (args, answer) in enumerate(cases(), 1):
            entry = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(answer is not None))))
            result = wrap("Semantics_3a_Fault")
            if answer is OVERFLOW:
                # A failed check inside `defined` leaves the entry itself at Fault.
                entry = result
            elif answer is not None:
                value = wrap("Semantics_3a_Limit", wrap("True"), 0) if answer == -1 else wrap("Semantics_3a_Word", answer)
                result = wrap("Semantics_3a_Good", value)
            for fn, want in (("Requires_3a_entry", entry), ("Capture_3a_tree", result)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn)
                assert got == book.quote(want), (count, fn, got.pretty(), answer)
    finally:
        book.fuel, book.nodes = fuel, size
        sys.setrecursionlimit(limit)
    print("Checked", count, "entries and comparisons for life_isl_cmp_fn")


def check_inputs(proof, capture, receipt):
    """Distinguish the two hashes, the signed ordinals and the selected columns."""
    signature, name, target = receipt["signature"], receipt["function"], receipt["wasm"]
    kernel.audit_inputs(proof, signature, capture, name, target)
    # Both element types use eight-byte words. Swap their signedness in the
    # signature and the capture together, leaving the declared types fixed.
    root, = capture["functions"]
    (h, unsigned), (ids, signed) = root["integer_slices"]
    assert (unsigned, signed) == (9, 5)
    swapped = [[h, signed], [ids, unsigned]]
    altered = {**capture, "functions": [{**root, "integer_slices": swapped}]}
    try:
        kernel.audit_inputs(proof, {**signature, "integer_slices": swapped}, altered, name, target)
    except ValueError as exc:
        assert "invalid integer slice layout" in str(exc), exc
    else:
        raise AssertionError("accepted exchanged hash and ordinal types")

    def column(offset, ordinal, width):
        return kernel.constructor("Wasm_3a_Column", kernel.nat(offset), kernel.nat(ordinal),
                                  kernel.constructor(f"Wasm_3a_{width}"), kernel.constructor("Wasm_3a_Unknown"))

    def words(address, cells):
        return kernel.constructor("Wasm_3a_Rows", address, kernel.nat(8), column(0, 0, "Word"), cells)

    edits = [
        ("reuse the first hash", words("x10", "x5"), words("x10", "x4")),
        ("read ordinals at the hash address", words("x11", "x6"), words("x10", "x6")),
        ("use token start for end", column(12, 2, "Dword"), column(8, 2, "Dword")),
        ("read an eight-byte node symbol", column(52, 11, "Dword"), column(52, 11, "Word")),
    ]
    start = proof.index("\nTarget_3a_inputs :")
    inputs = proof[start:proof.index("\n\n", start + 1)]
    for label, old, new in edits:
        assert inputs.count(old) == 1, label
        try:
            kernel.audit_inputs(proof.replace(inputs, inputs.replace(old, new)), signature, capture, name, target)
        except ValueError as exc:
            assert "unexpected Target.inputs" in str(exc), exc
        else:
            raise AssertionError(f"accepted {label}")
    print("Rejected exchanged slice types and", len(edits), "incorrect initial bindings")


def check_source(folder):
    ir, root, cap = checked_rows(folder)
    name = cap.evidence["function"]
    assert name == "life_isl_cmp_fn"
    assert cap.modules()["Capture.bend"] == (folder / "Capture.bend").read_text()
    source_literals(folder, cap, [
        (name, b"if local_h0[a] < local_h0[b] { return -", b"1", b"2"),
        (name, b"if local_h1[a] > local_h1[b] { return ", b"1", b"2"),
        (name, b"let ta = if sa >= ", b"0", b"1"),
        (name, b"if ta < 0 && tb < 0 { return ", b"0", b"1"),
        (name, b"let mn = if la < lb { la } else { lb };\n    for i in ", b"0", b"1"),
        (name, b"if ca < cb { return -", b"1", b"2"),
        (name, b"if la > lb { return 1; }\n    return ", b"0", b"1"),
    ])
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values()
             if n["kind"] in (12, 18, 19)]
    # Change every absolute index to one relative to the end of its table.
    edits += [(n, "flags", n["flags"] | (1 << 29)) for n in ir["nodes"].values() if n["kind"] == 22]
    assert len(edits) == 90
    reject_ir(ir, root, edits, general=cap.evidence.get("general", False))
    reject_body_uses(folder, 80)


CHANGES = [
    ("reverse the primary hash", "5a0d00427f21060c010b02402001", "580d00427f21060c010b02402001"),
    ("reverse the second hash", "5a0d00427f21060c010b02402002", "580d00427f21060c010b02402002"),
    ("drop symbol zero on the left", "200a4200530d00", "200a4200570d00"),
    ("drop symbol zero on the right", "200b4200530d00", "200b4200570d00"),
    ("order two missing names", "20084200590d004200", "20084200590d004201"),
    ("ignore token zero", "20074200590d00427f", "20074200550d00427f"),
    ("add the first start offset", "6bac2107", "6aac2107"),
    ("add the second start offset", "6bac2108", "6aac2108"),
    ("walk the longer name", "20072008590d002007", "20072008570d002007"),
    ("skip the first byte", "4200210a02400340", "4201210a02400340"),
    ("reverse the byte order", "201120124f", "201120124d"),
    ("skip every other byte", "200a42017c210a", "200a42027c210a"),
    ("prefer longer prefixes", "20072008590d00427f", "20072008570d00427f"),
    ("break a tie", "420021060c00", "420121060c00"),
]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "execution", "compiled"} <= receipt["checks"].keys()
    assert "partial" not in receipt
    check_source(folder)
    proof = (folder / "Proof.bendtt").read_text()
    check_inputs(proof, json.loads((folder / "capture.json").read_bytes()), receipt)
    examples(ClosedBook(proof))
    del proof
    # runs connects the quoted T.code() to the machine state used by its loop proof.
    reject_wasm(folder, receipt, CHANGES, goal="BACKEND.runs")
    changed_steps(folder, receipt, CHANGES, oracle="island_compare.mjs")
