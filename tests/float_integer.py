"""Entry and exit checks for the integer part of a decimal or hexadecimal float."""
import json

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from closed_terms import ClosedBook
from loop_cases import cases, seq


def parts():
    for text, value in [
        (b"", 0), (b"0", 0), (b"0x", 0), (b"0X", 0), (b"x7", 0), (b"1x7", 1),
        (b"0_1", 1), (b"__0x7", 0), (b"012.34", 12), (b"89_e7", 89), (b"8f9", 8),
        (b"0x_.1", 0), (b"0X1_2AFp-2", 0x12af), (b"0xaf_Af__", 0xafaf),
        (b"0x9g8", 9), (b"0x0_ffG", 255), (b"1\x00_2", 1), (b"0x\xff", 0),
        (b"9223372036854775808", 1 << 63), (b"18446744073709551615", -1),
        (b"18446744073709551616", 0), (b"0x1000000000000000a", 10),
    ]:
        yield (seq(text),), True, value


def changes(folder):
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    literals = [n for n in ir["nodes"].values() if n["kind"] == 12 and n["id"] >= root]
    assert len(literals) == 14

    def edits(signed):
        return [(n, "integer", n["integer"] + 1) for n in literals if (n["type_id"] == 5) == signed]

    # The independent source reader checks the byte and unsigned literals.
    reject_ir(ir, root, edits(True), general=True)
    reject_stale_source(folder, ir, root, original, edits(False))


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "certified", "execution", "satisfiable"} <= record["checks"].keys()
    changes(folder)
    cases(ClosedBook((folder / "Proof.bendtt").read_text()), parts)
    reject_wasm(folder, record, [
        ("prefix length", "42208842025904", "42208842015904"),
        ("upper-case prefix", "41d800460b", "41d900460b"),
        ("hexadecimal radix", "42102102", "420f2102"),
        ("prefix length skipped", "420221030c", "420121030c"),
        ("underscore", "41df00460d", "41de00460d"),
        ("invalid digit", "22074200530d", "22074200550d"),
        ("radix comparison", "20072002590d", "20072002550d"),
        ("accumulation", "20027e20077c", "20027e20077d"),
        ("next byte", "200342017c2103", "200342027c2103"),
    ], goal="BACKEND.runs")
