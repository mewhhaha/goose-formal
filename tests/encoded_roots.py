"""Root translation through a source map or the first matching temporary ID."""
import json
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from loop_cases import cells, seq
from proof_terms import wrap
from step_entries import outcome


def examples():
    # The zero root precedes either lookup. Even a match in the slice
    # cannot override an existing source, including source zero.
    yield [], 0, [], 0
    yield [13], 0, [0], 0
    for value in (0, 7, (1 << 31) - 1):
        yield [0, value], 1, [1, 1], value
        yield [0, -1, value], 2, [], value
    for table in ([], [0], [1, -1], [1, -(1 << 31)]):
        yield table, 1, [], -1000000000
        yield table, 1, [-1, 0, 2], -1000000000
        yield table, 1, [1], -2
        yield table, 1, [2, 1, 1], -3
        yield table, 1, [-1, 0, 1], -4
    yield [], (1 << 31) - 1, [-1, (1 << 31) - 1], -3
    yield [], 1 << 31, [-(1 << 31)], -1000000000
    yield [], (1 << 32) + 1, [1], -1000000000
    yield [], (1 << 63) - 1, [1, -1], -1000000000
    for root in (-1, -(1 << 63)):
        yield [], root, [0, -1], None
        yield [2, 3], root, [], None


def table(values):
    return cells(*([n % (1 << 32)] for n in values))


def results(book):
    limit = sys.getrecursionlimit()
    fuel, nodes = book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for size in (0, 1, 2, 70):
            for exponent in (0, 1, 13, 31, 62):
                assert book.invoke("Model_3a_initial__power", (size, exponent)) == exponent
        for i, (sources, root, ids, expected) in enumerate(examples(), 1):
            args = table(sources), root % (1 << 64), table(ids)
            book.fuel, book.nodes = fuel, nodes
            entry = outcome(book, args, "Requires_3a_entry")
            assert entry.pretty() == f"S.Good{{S.Bit{{{root >= 0}{{}}}}}}", (i, entry)
            actual = outcome(book, args, "Capture_3a_tree")
            if expected is None:
                want = wrap("Semantics_3a_Fault")
            elif expected == -1000000000:
                # The named signed constant is a vector of 32 little-endian bits.
                bits = seq([wrap(str(bool(expected & (1 << j)))) for j in range(32)])
                want = wrap("Semantics_3a_Good", wrap("Semantics_3a_Flags", bits))
            else:
                want = wrap("Semantics_3a_Good", wrap("Semantics_3a_Word", expected % (1 << 32)))
            assert actual == book.quote(want), (i, actual.pretty(), expected)
            book.fuel, book.nodes = fuel, nodes
            assert book.quote(book.invoke("Model_3a_run", args)) == actual, (i, expected)
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", i, "entry conditions and signed root results")


def check_source(folder):
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    other = {37: 38, 39: 40, 42: 41, 22: 21}
    edits = [(n, "integer", other[n["integer"]] if n["kind"] == 19 else n["integer"] + 1)
             for n in ir["nodes"].values() if n["kind"] in (12, 19)]
    assert len(edits) == 11
    reject_ir(ir, root, edits, general=True)


def exit_views():
    # Identical i32.const encodings have two possible views in the machine.
    from trusted.layout import Reader
    from trusted.wasm import Body

    def quoted(code):
        body = Body.read(Reader(bytes.fromhex(code)), None, [])
        before = body.code
        body.integer_exit()
        return before, body.code

    for n, flag in enumerate(("False32", "True32")):
        write = f"410{n}21030c00"
        code = f"230121040240{write}0b2004240120030b"
        before, after = quoted(code)
        assert before != after and after == before.replace(flag + "{}", f"Small32{{{n}n}}")
        for changed in (
            code.replace("2103", "2102"),           # another local
            code.replace("0c00", ""),               # fall through
            code.replace("2003", "2002"),           # a different result
            code.replace("0240", "20031a0240"),     # the local also serves another purpose
        ):
            before, after = quoted(changed)
            assert before == after


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert record["function"] == "life_par_enc_root" and "total" in record["checks"]
    exit_views()
    check_source(folder)
    results(ClosedBook((folder / "Proof.bendtt").read_text()))
    reject_wasm(folder, record, [
        ("invert zero shortcut", "4200520d00", "4200510d00"),
        ("change root zero", "410021030c01", "410121030c01"),
        ("replace table length test", "42208853450d00", "42208857450d00"),
        ("reject source zero", "20054100480d00", "200541004c0d00"),
        ("include end index", "20062007590d01", "20062007550d01"),
        ("reverse id match", "ac2001520d00", "ac2001510d00"),
        ("shift first temporary id", "427e20087da7", "427d20087da7"),
        ("reverse temporary offset", "427e20087da7", "427e20087ca7"),
        ("change missing sentinel", "4180ec94a37c", "4181ec94a37c"),
    ], goal="BACKEND.initial_code_same")
