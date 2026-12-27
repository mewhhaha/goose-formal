"""Pin the offset, byte comparison and first-match semantics of source_spmd_find_file."""
import json

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from loop_cases import cases, cells, seq


def lookup(pool, rows, wanted):
    files = cells(*([start % (1 << 64), size % (1 << 64)] for start, size in rows))
    return seq(pool), files, seq(wanted)


def paths():
    yield lookup(b"", [], b""), True, "absent"
    yield lookup(b"", [(0, 0)], b""), True, 0
    yield lookup(b"a", [(0, 1)], b""), True, "absent"
    yield lookup(b"a", [(1, 0)], b""), True, 0
    yield lookup(b"a", [(1, 0)], b"a"), True, "absent"
    rows = [(0, 2), (2, 2), (4, 1), (2, 2), (5, 0)]
    for wanted, expected in ((b"ab", 0), (b"ac", 1), (b"b", 2), (b"", 4),
                             (b"a", "absent"), (b"aba", "absent"), (b"ad", "absent")):
        yield lookup(b"abacb", rows, wanted), True, expected
    yield lookup(b"a\x00\xff", [(1, 2)], b"\x00\xff"), True, 0
    yield lookup(b"a\x00\xff", [(1, 2)], b"\x00\xfe"), True, "absent"
    for broken in ((-1, 1), (0, -1), (1, 1), (2, 0), ((1 << 63) - 1, 1), (1, (1 << 63) - 1)):
        yield lookup(b"a", [broken], b"a"), False, None
    # The sufficient condition checks every row, even after an early hit.
    yield lookup(b"a", [(0, 1), (2, 0)], b"a"), False, 0
    yield lookup(b"a", [(0, 1), (2, 0)], b"b"), False, None


def changes(folder):
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    other = {21: 22, 38: 37}
    edits = [(n, "integer", other[n["integer"]] if n["kind"] == 19 else n["integer"] + 1)
             for n in ir["nodes"].values() if n["kind"] in (12, 19)]
    assert len(edits) == 4
    reject_ir(ir, root, edits, general=True)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert "total" in record["checks"]
    changes(folder)
    cases(ClosedBook((folder / "Proof.bendtt").read_text()), paths)
    reject_wasm(folder, record, [
        ("file loop bound", "200420055a0d01", "20042005560d01"),
        ("file stride", "2004a7418c016c6a", "2004a74188016c6a"),
        ("path length column", "418c0110fd1741086a4108", "418c0110fd1741006a4108"),
        ("slice end", "2903007c2109", "2903007d2109"),
        ("same length", "2008422088510d00", "2008422088520d00"),
        ("byte comparison", "2d0000460d00", "2d0000470d00"),
        ("next file", "200442017c2104", "200442027c2104"),
        ("missing file", "427f21020c00", "420021020c00"),
    ], goal="BACKEND.runs")
