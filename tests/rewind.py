"""Check the retained prefix and every field overwritten by parse_rewind."""
import json
import sys

from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit
from proof_terms import wrap
from stack_scan import seq, table
from step_entries import MINUS_ONE, outcome


def frame_limits(book):
    """Continue placing a 64-byte row after a switch of sections."""
    def w(name, *args):
        return wrap("Wasm_3a_" + name, *args)

    segment = w("Placing", 16)
    empty, base = w("EmptyStack"), w("BaseLocals")
    tail = w("Push", w("Frame", 0), empty)
    row = w("Header", 8, w("Rows", 16, 64, w("Reserved", w("Unknown")), wrap("Nil")))
    code = w("Step", w("Add32"), w("End"))
    for top in (48, 64):
        state = book.invoke("Wasm_3a_placing__state", (row, top))
        available = book.invoke("Wasm_3a_live__top", (state,))
        assert book.number(available) == top
        for offset in (48, 52, 56, 60, 64, 65):
            stack = w("Push", w("Small", offset), tail)
            start = w("Run", base, stack, state)
            result = book.invoke("Wasm_3a_part__exec", (segment, code, start, 0, available))
            pushed = w("Run", base, w("Push", w("Frame", offset), empty), state)
            expected = w("Fork", wrap(str(offset <= top)), pushed, w("Trap"))
            assert book.quote(result) == book.quote(expected), (top, offset, book.quote(result).brief(130))
    print("Checked 12 frame offsets across two allocation sizes")


def frame_rows(book):
    """The compact and materialized frame copies settle to the same table."""
    def w(name, *args):
        return wrap("Wasm_3a_" + name, *args)

    empty, base, unknown = w("EmptyStack"), w("BaseLocals"), w("Unknown")
    cols = unknown
    for i in reversed(range(3)):
        cols = w("Column", i * 4, i, w("Dword"), cols)
    cells = seq([atom("PowerCell", 5), atom("Ones", 32), atom("Scalar", 47)])
    original = [(10, 11, 12), (20, 21, 22), (30, 31, 32)]
    values = (47, (1 << 32) - 1, 32)
    nil = wrap("Nil")

    def state(rows, top, todo, items):
        building = w("Building", 12, 1, cols, todo, rows, items, wrap("False"), nil)
        return w("Writing", w("Saved"), nil, nil, 0, 0, 12, w("Area", top, base, building))

    for rows, i in [([], 0), (original, 0), (original, 1), (original, 2), (original, 3)]:
        before, after = table(*rows), table(*(values if n == i else row for n, row in enumerate(rows)))
        for compact in (True, False):
            change = w("Rows", 0, 12, unknown, after) if compact else w("RowArgument", 12, seq(values))
            updated = w("Linking", state(before, 12, cols, nil), unknown, before, w("Existing", i, change, 0))
            for top, offset, size, ok in [(12, 0, 12, True), (11, 0, 12, False), (12, 1, 12, False), (12, 0, 8, False)]:
                start = state(before, top, unknown, cells)
                args = (start, size, offset, i, base, empty, unknown, before, unknown, wrap(str(compact)))
                result = book.quote(book.invoke("Wasm_3a_replace__row", args))
                assert result.args[0] == book.quote(wrap(str(ok))), (i, compact, top, offset, size)
                if ok:
                    expected = w("Fork", wrap("True"), w("Run", base, empty, updated), w("Trap"))
                    assert result == book.quote(expected), (i, compact)
                    if compact:
                        def place(layout):
                            frame = (layout, size, offset, i, base, empty, start, before)
                            return book.quote(book.invoke("Wasm_3a_place__frame", frame))

                        assert place(cols) == book.quote(w("Fork", wrap("True"), expected, w("Trap")))
                        assert place(unknown).args[0] == book.quote(wrap("False"))
                else:
                    assert result.args[2] == book.quote(w("Trap"))
            final = book.invoke("Wasm_3a_settle__part", (w("Placing", 16), updated, 0, 37))
            expected = w("Contents", atom("Good", atom("Table", after)), 12, 37)
            assert book.quote(final) == book.quote(expected), (i, compact)
    print("Checked 40 frame copies, ten layouts and ten settled tables")


def examples(book):
    empty = (0, 0, 47, *([(1 << 32) - 1] * 11))
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    n = 0
    try:
        sys.setrecursionlimit(max(limit, 50000))
        for length in (0, 1, 2, 4):
            rows = [(i + (1 << 50), i + (1 << 49), *range(3 + 16 * i, 15 + 16 * i)) for i in range(length)]
            for count in (*range(-1, length + 2), 1 << 32, (1 << 63) - 1, -(1 << 63)):
                n += 1
                args = table(*rows), count & MINUS_ONE
                book.fuel, book.nodes = fuel, size
                allowed = outcome(book, args, "Requires_3a_entry")
                assert allowed == book.quote(atom("Good", bit(count >= 0))), (length, count)
                if count < 0:
                    expected = atom("Fault")
                else:
                    # Keep the original table length even when count exceeds it.
                    data = table(*rows[:count], *([empty] * max(0, length - count)))
                    expected = atom("Good", atom("Field", 4, atom("Table", data), atom("EmptyRecord")))
                book.fuel, book.nodes = fuel, size
                answer = outcome(book, args, "Capture_3a_tree")
                assert answer == book.quote(expected), (length, count, answer.brief(120))
        print("Checked", n, "rewind conditions and final node tables")
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["function"] == "parse_rewind"
    assert "partial" not in receipt and {"total", "satisfiable", "execution"} <= receipt["checks"].keys()
    assert not receipt.get("known")
    reject_body_uses(folder, 23)
    book = ClosedBook((folder / "Proof.bendtt").read_text())
    examples(book)
    frame_limits(book)
    frame_rows(book)
    changes = [
        ("start at the uninitialized end", "20012107", "20082107"),
        ("read a different table", "2107200041f60210fd174110", "2107200041f60210fd174118"),
        ("shift the saved row count by 31", "4220882108", "421f882108"),
        ("stop on strictly greater", "590d012007", "550d012007"),
        ("clear the limit row", "20072109", "20082109"),
        ("write to a different table", "0240200041f60210fd174110", "0240200041f60210fd174118"),
        ("reverse the unsigned row check", "5a044041e600", "54044041e600"),
        ("halve the row stride", "4106746a", "4105746a"),
        ("put one in the integer column", "220421054200", "220421054201"),
        ("put one in the flags", "6a21054200", "6a21054201"),
        ("substitute another node kind", "412f2106", "412e2106"),
        ("keep token zero", "41146a2105427f", "41146a21054200"),
        ("give the empty node a child", "41186a2105427f", "41186a21054200"),
        ("point next at the first node", "41206a2105427f", "41206a21054200"),
        ("retain a type link", "41306a2105427f", "41306a21054200"),
        ("give the empty node an auxiliary slot", "413c6a2105427f", "413c6a21054200"),
        ("copy the cleared row to scratch", "200341c000", "200441c000"),
        ("copy the old row into itself", "200441c000", "200341c000"),
        ("advance by two nodes", "20074201", "20074202"),
    ]
    reject_wasm(folder, receipt, changes, goal="runs*")
