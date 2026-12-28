"""Check both lifetime walks, including the first cached or recursive row."""
import json
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def frame(parent, recursive=0, epoch=0, cached=0):
    # Include unrelated cells, also after both writes.
    return (79, parent, *range(2, 27), recursive, *range(28, 33), epoch, cached, 999)


def examples(book):
    mask = (1 << 64) - 1
    high = (1 << 63) - 1
    low = -(1 << 63)
    base = frame(17, 1)
    first = frame(17, 1, 7, -9)
    cached = frame(17, 0, 7, -19)
    missing = frame(17)
    link = frame(1)
    cycle = object()
    # Row zero is a sentinel. At a stop, even a missing or cyclic
    # parent needs no lookup and the cached data on that row stays put.
    cases = [
        ([], 0, 7, 0, ()),
        ([], -1, 7, 0, ()),
        ([], low, 7, 0, ()),
        ([], 1, 7, None, ()),
        ([base, first], 2, 7, None, ()),
        ([base, first], high, 7, None, ()),
        ([base, missing], 1, 7, None, ()),
        ([base, first], 1, 7, 1, ()),
        ([base, cached], 1, 7, -19, ()),
        ([base, cached], 1, 6, None, ()),
        ([base, link], 1, 7, cycle, ()),
        ([base, frame(2), link], 2, 7, cycle, ()),
        ([base, frame(2, 1), link], 2, 7, 1, (2,)),
        ([base, first, link, frame(2)], 3, 7, 1, (2, 3)),
        ([base, cached, link, frame(2)], 3, 7, -19, (2, 3)),
        ([base, missing, link, frame(2)], 3, 7, None, ()),
        ([base, frame(0), link, frame(2)], 3, 7, 0, (1, 2, 3)),
        ([base, frame(low), link], 2, high, 0, (1, 2)),
        ([base, frame(3), frame(0), frame(2, 0, low, high), link], 4, low, high, (1, 4)),
        ([base, (11, 0), (12, 1)], 2, 7, 0, (1, 2)),
    ]
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    fault = wrap("Semantics_3a_Fault")
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for i, (frames, start, epoch, answer, changed) in enumerate(cases):
            args = table(*frames), epoch & mask, start & mask
            flag = fault if answer is cycle else wrap("Semantics_3a_Good",
                wrap("Semantics_3a_Bit", wrap(str(answer is not None))))
            value = fault
            if answer is not None and answer is not cycle:
                rows = [list(row) for row in frames]
                for index in changed:
                    row = rows[index]
                    row.extend([0] * (35 - len(row)))
                    row[33:35] = [epoch, answer]
                rest = wrap("Semantics_3a_Field", 45, wrap("Semantics_3a_Word", epoch & mask), wrap("Semantics_3a_EmptyRecord"))
                record = wrap("Semantics_3a_Field", 9, wrap("Semantics_3a_Table", table(*rows)), rest)
                value = wrap("Semantics_3a_Good", wrap("Semantics_3a_Pair", wrap("Semantics_3a_Word", answer & mask), record))
            for fn, want in (("Requires_3a_entry", flag), ("Capture_3a_tree", value)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn)
                assert got == book.quote(want), (i, fn, got.pretty())
            book.fuel, book.nodes = fuel, size
            model = book.quote(book.invoke("Model_3a_run", args))
            assert model == book.quote(value), (i, "Model.run", model.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", len(cases), "frame guards, answers and returned tables")


def controls(folder):
    ir, root, original = checked_rows(folder)
    from types import SimpleNamespace
    import proof_loops

    source = (folder / "PROOF.bend").read_text()
    marker = "import ./LoopAgreement.bend as Agreement"
    assert marker in source and proof_loops.requests_agreement(original, source)
    assert not proof_loops.requests_agreement(original, source.replace(marker, "# " + marker))
    for field in ("keyed", "receiver", "results", "loops"):
        changed = dict(original.evidence["functions"][0])
        del changed[field]
        absent = SimpleNamespace(evidence={"functions": [changed]}, known={})
        assert not proof_loops.requests_agreement(absent, source)
    assert original.reading == "+"
    entry, = original.evidence["functions"]
    assert entry["receiver"] == 0 and entry["keyed"] == [9]
    assert entry["loops"] == [{"limit": ["rows", 0, 9], "loops": []}] * 2
    nodes = ir["nodes"].values()
    edits = [(n, "integer", n["integer"] + 1) for n in nodes if n["kind"] in (12, 19)]
    assert len(edits) == 8
    tokens = ir["tokens"]
    fields = [n for n in nodes if n["kind"] == 21 and tokens[n["token"]]["text"] in
              ("parent", "recursive_call", "chain_epoch", "chain_recursive")]
    assert len(fields) == 7
    parent = next(n["symbol"] for n in fields if tokens[n["token"]]["text"] == "parent")
    epoch = next(n["symbol"] for n in fields if tokens[n["token"]]["text"] == "chain_epoch")
    edits += [(n, "symbol", epoch if n["symbol"] == parent else parent) for n in fields]
    reject_ir(ir, root, edits, general=True)


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "compiled"} <= set(receipt["checks"]) and "partial" not in receipt
    assert "preserves" in receipt["claims"] and "LoopAgreement.bend" in receipt["artifacts_sha256"]
    controls(folder)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_wasm(folder, receipt, [
        ("read another recursive flag", "41fd016a410110fd17", "41fc016a410110fd17"),
        ("invert the epoch test", "29030051450d00", "29030052450d00"),
        ("return the cached epoch", "41ae026a410810fd17410810fd172903002104", "41a6026a410810fd17410810fd172903002104"),
        ("follow a different field during search", "41086a410810fd17410810fd172903002103", "41106a410810fd17410810fd172903002103"),
        ("stop on the wrong row", "20052003510d01", "20052003520d01"),
        ("write the epoch into the answer", "41a6026a410810fd172107", "41ae026a410810fd172107"),
        ("cache the current frame", "200421062007410810fd17", "200521062007410810fd17"),
        ("follow a different field during fill", "41086a410810fd17410810fd172903002105", "41106a410810fd17410810fd172903002105"),
    ], goal="BACKEND.runs")
