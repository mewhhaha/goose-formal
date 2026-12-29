"""Check prefix and encoded sizes and where the padding search can stop."""
import json
import sys
from pathlib import Path

from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit, pair
from proof_terms import wrap
from stack_scan import table
from step_entries import MAX_COUNT, MINUS_ONE, outcome


def field(type_id=1, next_id=-1, *, pad=None):
    row = [0] * 14
    row[1] = (1 << 19) if pad is not None else 0
    mask = (1 << 32) - 1
    row[6], row[10], row[13] = next_id & mask, type_id & mask, (pad or 0) & mask
    return row


def cases(name):
    prefix = name == "cg_record_prefix"
    padding = name == "cg_sroa_has_padding"
    empty = atom("EmptyRecord")

    def word(value):
        return atom("Word", value & MINUS_ONE)

    def case(nodes, expected, *, start=0, stop=-1, index=0, wide=False, sizes=(),
             encoded=(), direct=(), extras=()):
        layout = [0] * 17
        layout[4], layout[16] = start, stop
        types = table(layout)
        program = atom("Field", 5, atom("Table", types), empty)
        numbers = flags = empty
        # The width flag is part of the size key only.
        for key, width in sizes:
            args = pair(program, pair(word(key), pair(bit(wide), empty)))
            numbers = pair(pair(args, word(width)), numbers)
        for key in encoded:
            args = pair(program, pair(word(key), empty))
            flags = pair(pair(args, bit(True)), flags)
        if padding:
            inputs = table(*nodes), types, index & MINUS_ONE, numbers, wrap(str(wide))
            answer = bit(bool(expected))
        else:
            offsets = table(*[(0, 0, 0, 0, 0, 0, v) for v in extras])
            inputs = (table(*nodes), types, table(), table(*[(v,) for v in direct]),
                      offsets, index & MINUS_ONE, empty, numbers)
            inputs += (wrap(str(wide)),) if prefix else (flags, wrap(str(wide)))
            answer = word(expected or 0)
        return inputs, expected is not None, answer

    zero = False if padding else 0 if prefix else 1
    for i in (-1, 1, 1 << 32):
        yield case([], None, index=i)
    for i in (-1, -3, -(1 << 63)):
        yield case([], zero, start=i)
    yield case([], None)
    yield case([field(next_id=2)], None)
    yield case([field(next_id=0)], None)
    yield case([field(next_id=1), field(next_id=0)], None)
    yield case([field(next_id=1), field()], None, sizes=[(1, MAX_COUNT)])
    yield case([field(next_id=1), field()], None, sizes=[(1, -(1 << 63))])
    two = [field(1, 1), field(2)]
    for wide in (False, True):
        widths = [(0, 9), (1, 7), (2, 2)]
        yield case(two, False if padding else 9, sizes=widths, wide=wide)
        yield case([field()], True if padding else 7, sizes=widths, wide=wide)
        yield case([field(-1)], True if padding else 13, sizes=[(-1, 13)], wide=wide)
    if padding:
        yield case([], True, start=-1, sizes=[(0, 8)])
        # A padding field stops the search before a cyclic or missing suffix.
        for i in (0, 1, 8):
            yield case([field(next_id=i, pad=0)], True)
            yield case([field(next_id=1), field(next_id=i, pad=-1)], True)
        return
    if prefix:
        # A tail need not itself be readable.
        yield case([], 0, start=4, stop=4)
        yield case([field(next_id=6)], 3, stop=6, sizes=[(1, 3)])
        yield case([field(next_id=1), field(next_id=0, pad=18)], 5, stop=1, sizes=[(1, 5)])
    else:
        yield case(two, 17, sizes=[(1, 7), (2, 2)], encoded=[2])
        yield case(two, 20, sizes=[(1, 7), (2, 2)], encoded=[1, 2])
        yield case(two, None, sizes=[(1, MAX_COUNT)], encoded=[2])
    for offset in (-17, -1, 0, 1, 13, (1 << 31) - 1):
        yield case([field(pad=offset)], offset if prefix else max(1, offset))
    wide_pad = field(pad=-(1 << 31))
    for slots in ([], [0], [1 << 31], [(1 << 32) - 1], [2]):
        yield case([wide_pad], None, direct=slots, extras=[3])
    yield case([wide_pad], 1 << 40, direct=[2], extras=[7, 1 << 40])
    yield case([field(next_id=1), wide_pad], (1 << 40) + 7, direct=[0, 1],
               extras=[1 << 40], sizes=[(1, 7)])
    yield case([field(next_id=1), wide_pad], None, direct=[0, 1],
               extras=[MAX_COUNT], sizes=[(1, 1)])


def examples(book, name):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 40000))
        for count, (args, allowed, expected) in enumerate(cases(name), 1):
            book.fuel, book.nodes = fuel, size
            good = outcome(book, args, "Requires_3a_entry")
            assert (good == book.quote(atom("Good", bit(True)))) == allowed, (count, good.pretty())
            if allowed:
                got = outcome(book, args, "Capture_3a_tree")
                want = atom("Good", expected)
                assert got == book.quote(want), (count, got.pretty(), book.quote(want).pretty())
        print("Checked", count, "layout entries and answers for", name)
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size



def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    assert "partial" not in receipt and {"total", "satisfiable", "execution"} <= receipt["checks"].keys()
    callees = {"cg_size"}
    if name != "cg_sroa_has_padding":
        callees.add("node_extra_slot")
        assert "calls" in receipt["checks"]
        rules = {c["function"]: c["requires"] for c in receipt["contracts"]["calls"]}
        path = Path(__file__).resolve().parents[1] / "examples/known/node_layout_aux.json"
        assert rules == {c["function"]: c["requires"] for c in json.loads(path.read_bytes())}
    if name == "cg_byte_record_bound":
        callees.add("cg_encoded_scalar")
    assert set(receipt["known"]) == callees
    reject_body_uses(folder, {"cg_sroa_has_padding": 18, "cg_record_prefix": 26, "cg_byte_record_bound": 25}[name])
    examples(ClosedBook((folder / "Proof.bendtt").read_text()), name)
    changes = {
        "cg_sroa_has_padding": [
            ("start with a nonzero total", "42002106", "42012106"),
            ("stop at a nonnegative field", "2107024003402007420053", "2107024003402007420059"),
            ("reverse the padding test", "834200510d00", "834200520d00"),
            ("miss the early return", "410121020c03", "410021020c03"),
            ("read the preceding column for the field type", "41306a4104", "412c6a4104"),
            ("subtract each size", "10db0e7c2106", "10db0e7d2106"),
            ("claim equality indicates padding", "20062005522102", "20062005512102"),
        ],
        "cg_record_prefix": [
            ("skip the first nonnegative field", "2005420059047f", "2005420053047f"),
            ("include the tail", "29030052054100", "29030051054100"),
            ("reverse the padding test", "83420052450d00", "83420051450d00"),
            ("change the wide offset sentinel", "428080808078510d00", "428180808078510d00"),
            ("zero extend a compact offset", "200aac2103", "200aad2103"),
            ("read the preceding wide column", "41186a410810fd", "41106a410810fd"),
            ("subtract a padding offset", "20037c21040c01", "20037d21040c01"),
            ("subtract the field size", "10db0e7c2104", "10db0e7d2104"),
            ("read the right child as next", "41206a410410fd", "41286a410410fd"),
        ],
        "cg_byte_record_bound": [
            ("misclassify padding", "834200510d00", "834200520d00"),
            ("return the sentinel as a compact offset", "428080808078510d00", "428080808078520d00"),
            ("zero extend the compact offset", "2009ac2103", "2009ad2103"),
            ("subtract a padding offset", "20037c21040c01", "20037d21040c01"),
            ("reduce the encoded allowance", "2004420a7c", "200442097c"),
            ("subtract the field size", "10db0e7c2104", "10db0e7d2104"),
            ("invert the final size comparison", "20044201590d00", "20044201530d00"),
            ("allow an empty byte budget", "420121020c01", "420021020c01"),
        ],
    }
    reject_wasm(folder, receipt, changes[name], goal="runs*")
