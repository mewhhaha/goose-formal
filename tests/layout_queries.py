"""A layout lookup at or beyond the end never reads a row."""
import json

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def examples(book, packed):
    word = 1 << 64
    widths = (0, 1, 0, 1) if packed else (0, 17, (1 << 31) - 1, 1 << 31, (1 << 32) - 1)
    fuel, nodes = book.fuel, book.nodes
    count = 0
    for end in range(len(widths) + 1):
        values = widths[:end]
        rows = table(*[(v,) for v in values])
        for i in [-(1 << 63), -1, *range(end + 1), 1 << 32, (1 << 63) - 1]:
            count += 1
            if packed:
                flag = 0 <= i < end and bool(values[i])
                answer = wrap("Semantics_3a_Bit", wrap(str(flag)))
            elif i < 0 or i >= end:
                # The literal -1 has a different representation from a
                # sign-extended row containing the same bit pattern.
                answer = wrap("Semantics_3a_Limit", wrap("True"), 0)
            else:
                value = values[i]
                if value >= 1 << 31:
                    value -= 1 << 32
                answer = wrap("Semantics_3a_Word", value % word)
            book.fuel, book.nodes = fuel, nodes
            actual = outcome(book, (rows, i % word), "Capture_3a_tree")
            assert actual == book.quote(wrap("Semantics_3a_Good", answer)), (values, i, actual.pretty())
    print("Checked", count, "layout lookups")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "compiled"} <= set(receipt["checks"]) and "partial" not in receipt
    assert not receipt.get("contracts")
    packed = receipt["function"] == "cc_is_packed"
    ir, root, original = checked_rows(folder)
    fields = original.evidence["functions"][0]["projected"]["observed"]
    assert [f["name"] for f in fields] == ["layout.packed_structs" if packed else "layout.field_indices"]
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values() if n["kind"] in (12, 19)]
    assert len(edits) == 5
    reject_ir(ir, root, edits)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()), packed)
    if packed:
        changes = [
            ("skip index zero", "420059047f", "420055047f"),
            ("read the row at the end", "42208853054100", "42208857054100"),
            ("read the neighboring byte", "2d000005", "2d000105"),
        ]
    else:
        changes = [
            ("skip index zero", "4200530d00", "4200570d00"),
            ("change the missing index", "427f2102", "427e2102"),
            ("lose the sign of a negative i32", "280200ac", "280200ad"),
        ]
    reject_wasm(folder, receipt, changes)
