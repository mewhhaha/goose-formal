"""The active checker row includes the six copied fields of its nested flow mark."""
import json
import sys

from changes import changed_steps, checked_rows, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from node_origins import source_literals
from trusted import kernel
from proof_terms import wrap
from step_entries import MAX_COUNT, MINUS_ONE, outcome, rows


EDITS = (
    ("function node from zero local", "2001210b", "200c210b"),
    ("overwrite node with flow mark", "200541086a2105", "200541006a2105"),
    ("omit final mark field", "4130fc0a", "4128fc0a"),
    ("reverse append decision", "8851450d00", "8852450d00"),
    ("keep prior length on append", "41016a2107", "41006a2107"),
    ("short append", "4138fc0a00002008", "4130fc0a00002008"),
    ("wrong replacement stride", "a741386c6a", "a741306c6a"),
    ("short replacement", "4138fc0a00000b", "4130fc0a00000b"),
    ("incorrect active count", "42017c210b", "42027c210b"),
)


def outcomes(book):
    """Compare every column and count on both paths, including untouched rows."""
    def value(key, *parts):
        return wrap("Semantics_3a_" + key, *parts)

    mark = MINUS_ONE - 3, 3, 1 << 63, MAX_COUNT, 0, 991
    fuel, nodes = book.fuel, book.nodes
    count = 0
    for length in (0, 1, 3):
        table = [rows(*range(7 * i + 1, 7 * i + 8)) for i in range(length)]
        positions = {MINUS_ONE, 0, 1, length, length + 1, MAX_COUNT}
        if length:
            positions.add(length - 1)
        for used in sorted(positions):
            for node in (MAX_COUNT, MINUS_ONE - 5431):
                args = rows(*table), used, *mark, node
                valid = used <= length
                book.fuel, book.nodes = fuel, nodes
                entry = outcome(book, args, "Requires_3a_entry")
                assert entry == book.quote(value("Good", value("Bit", wrap(str(valid))))), (args, entry)
                want = value("Fault")
                if valid:
                    final = table[:]
                    final[used:used + 1] = [rows(node, *mark)]
                    field = value("Field", 105, value("Word", used + 1), value("EmptyRecord"))
                    want = value("Good", value("Field", 53, value("Table", rows(*final)), field))
                book.fuel, book.nodes = fuel, nodes
                got = outcome(book, args, "Capture_3a_tree")
                assert got == book.quote(want), (args, got.pretty(), book.quote(want).pretty())
                count += 1
    assert count == 32


def check_inputs(proof, captured, receipt):
    """The mark comes from a distinct argument and starts immediately after the node."""
    signature, name, target = receipt["signature"], receipt["function"], receipt["wasm"]
    kernel.audit_inputs(proof, signature, captured, name, target)

    def slot(tag, *terms):
        return kernel.constructor("Wasm_3a_" + tag, *terms)

    def cell(offset, value):
        return slot("Cell", kernel.nat(offset, 8191), slot("Long", value), slot("Unknown"))

    def column(offset, width):
        return slot("Column", kernel.nat(offset), kernel.nat(6), slot(width), slot("Unknown"))

    def reject(altered, metadata, label):
        try:
            kernel.audit_inputs(altered, signature, captured, name, metadata)
        except ValueError as exc:
            assert "unexpected Target.inputs" in str(exc), exc
        else:
            raise AssertionError(label)

    start = proof.index("\nTarget_3a_inputs :")
    inputs = proof[start:proof.index("\n\n", start + 1)]
    for label, old, new in [
        ("copy exits twice", slot("Long", "x7"), slot("Long", "x6")),
        ("read narrowed at exits", cell(40, "x7"), cell(32, "x7")),
        ("write narrowed into exits", column(48, "Word"), column(40, "Word")),
        ("narrow final column", column(48, "Word"), column(48, "Dword")),
        ("counter one slot early", cell(1752, "x1"), cell(1744, "x1")),
    ]:
        assert inputs.count(old) == 1, label
        reject(proof.replace(inputs, inputs.replace(old, new)), target, label)
    reject(proof, {**target, "procedure": {**target["procedure"], "rows": []}}, "missing spare row")


def check_source(folder):
    ir, root, cap = checked_rows(folder)
    assert cap.reading == "="
    source_literals(folder, cap, [("check_push_function", b"c.checking_count += ", b"1", b"2")])
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (12, 19, 22, 36)]
    assert len(edits) == 5
    reject_ir(ir, root, edits)
    reject_body_uses(folder, 21)


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "execution", "compiled"} <= receipt["checks"].keys()
    assert "partial" not in receipt
    target = receipt["wasm"]
    assert target["procedure"]["rows"] == [[1032, 1]]
    assert target["procedure"]["stack"] == target["scratch_bytes"] == 56
    assert target["empty_channels"]
    check_source(folder)
    proof = (folder / "Proof.bendtt").read_text()
    check_inputs(proof, json.loads((folder / "capture.json").read_bytes()), receipt)
    limit = sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(limit, 20_000))
        outcomes(ClosedBook(proof))
    finally:
        sys.setrecursionlimit(limit)
    reject_wasm(folder, receipt, EDITS, goal="BACKEND.ran")
    changed_steps(folder, receipt, EDITS)
