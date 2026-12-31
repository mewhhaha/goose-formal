"""Decoding a set follows two module tables and the lifetime maps."""
import json
import sys

from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from loop_cases import cells
from proof_terms import wrap
from step_entries import outcome


GLOBALS = -1_000_000_000
MAX = (1 << 63) - 1
OK = (1, 0, -1, -1)


def arguments(*rows, index=1, first=0, count=None, root=1, base=0, typed=1):
    def word(i):
        return i % (1 << 32)

    if count is None:
        count = len(rows)
    alts = cells(*([word(a), word(b), word(t), 0, word(c)] for a, b, t, c in rows))
    sets = cells([word(-1), 1], [word(first), word(count)])
    symbols = cells([4], [9])
    order = cells([1], [word(-1)], [2])
    types = cells([4], [word(-1)])
    components = cells([0], [word(-2)])
    return (alts, sets, symbols, root % (1 << 64), order, types, components,
            word(index), base % (1 << 64), typed % (1 << 64))


def cases():
    yield arguments(index=0), True, True
    for i in (-1, -(1 << 31), 2, (1 << 31) - 1):
        yield arguments(index=i), True, False
    yield arguments(), True, True
    yield arguments(first=-1, count=-1), True, True
    yield arguments(OK, OK), True, True
    yield arguments((0, 0, -1, -1), OK, first=1, count=1), True, True
    yield arguments(OK, (0, 0, -1, -1)), True, False
    for enc, ok in [(0, False), (1, True), (2, True), (3, False), ((1 << 31) - 1, False),
                    (GLOBALS, True), (-1, True), (-2, False), (-3, False), (-4, False),
                    (-(1 << 31), False)]:
        yield arguments((enc, 0, -1, -1)), True, ok
        yield arguments((1, enc, -1, -1)), True, enc == 0 or ok
    yield arguments((GLOBALS, 0, -1, -1), root=-1), True, False
    yield arguments((1, GLOBALS, -1, -1), root=-1), True, False
    yield arguments((8, 0, -1, -1), base=2), True, True
    yield arguments((9, 0, -1, -1), base=2), True, False
    for t, c, ok in [(0, 0, True), (1, 0, False), (0, 1, False), (-2, 0, True), (0, -2, True)]:
        yield arguments((1, 0, t, c)), True, ok
    for first in (-1, 1, 1 << 30):
        yield arguments(OK, first=first), False, None
    yield arguments(OK, count=2), False, None
    yield arguments((1, 0, 2, 0)), False, None
    yield arguments((1, 0, 0, 2)), False, None
    # The guard checks every position even if a failed test ends the scan early.
    yield arguments((0, 0, 2, 2)), False, False
    yield arguments((1, 0, 1, 2)), False, False
    yield arguments((0, 0, -1, -1), count=2), False, False
    for tag in ((2, 0, -1, -1), (1, 2, -1, -1)):
        yield arguments(tag, base=MAX), False, None
        yield arguments(tag, base=1, typed=MAX), False, None
    yield arguments(OK, base=MAX, typed=MAX), True, True


class SetBook(ClosedBook):
    """Cancel common successors before evaluating a closed word difference."""

    def invoke(self, fn, args):
        if fn == "Semantics_3a_difference":
            # The last case removes one successor from each operand.
            # For -1 minus a negative root both can be close to 2**64.
            # Leave the boundary cases to the exported definition.
            width, a, b = args
            x, y = self.number(a), self.number(b)
            if (n := min(x, y)) > 512:
                args = width, x - n, y - n
        return super().invoke(fn, args)


def closed(book):
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes

    def result(bit):
        if bit is None:
            return wrap("Semantics_3a_Fault")
        return wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(bit))))

    try:
        sys.setrecursionlimit(max(limit, 20000))
        for count, (args, entry, answer) in enumerate(cases(), 1):
            for fn, want in (("Requires_3a_entry", entry), ("Capture_3a_tree", answer)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn)
                assert got == book.quote(result(want)), (count, fn, want, got.pretty())
            if entry:
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, "Capture_3a_tree", guard=True)
                assert got == book.quote(result(answer)), (count, "guarded", got.pretty())
            book.fuel, book.nodes = fuel, size
            want = wrap("None") if answer is None else wrap("Some", wrap(str(answer)))
            got = book.quote(book.invoke("Model_3a_run", args))
            assert got == book.quote(want), (count, "Model", answer, got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", count, "set decodings, entry conditions and extracted answers")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    reject_body_uses(folder, 48)
    closed(SetBook((folder / "Proof.bendtt").read_text()))
    # The first execution lemma matches the complete instruction list.
    # Each edit already fails there, before the loop induction.
    reject_wasm(folder, receipt, [
        ("treat a nonzero index as empty", "2001410047", "2001410046"),
        ("reject the empty set", "410121040c01", "410021040c01"),
        ("compare the set index without its sign", "200c420053", "200c420054"),
        ("use an unsigned bound for the set", "590b450d0041002104", "5a0b450d0041002104"),
        ("halve the set stride", "4103746a", "4102746a"),
        ("read the first offset as the count", "410810fd1741046a", "410810fd1741006a"),
        ("include the upper endpoint", "590d01200e", "550d01200e"),
        ("subtract the alternative index", "7c220f2010", "7d220f2010"),
        ("admit the first row past the table", "5a044041a59a01", "58044041a59a01"),
        ("round down the packed stride", "41156c6a", "41146c6a"),
        ("accept a missing root", "470d004100", "470d004101"),
        ("change the globals sentinel", "2105200b240b0c010b0240200a4180ec94a37c", "2105200b240b0c010b0240200a4181ec94a37c"),
        ("skip the first typed root", "2105200b240b0c010b0240200a410248", "2105200b240b0c010b0240200a41024c"),
        ("change the base multiplier", "4203200f7e20107c532105", "4202200f7e20107c532105"),
        ("include the typed limit", "532105200b", "572105200b"),
        ("shift the global order map", "41a0016a411810fd17411810fd17220a28021445047e200a29030005200a41999a0110ff170b422088590b450d0041002105", "41a4016a411810fd17411810fd17220a28021445047e200a29030005200a41999a0110ff170b422088590b450d0041002105"),
        ("use root again for from", "411510fd1741046a", "411510fd1741006a"),
        ("reject a missing origin", "4100470d0041012106", "4100470d0041002106"),
        ("shift the symbol map", "41ec056a411810fd17411810fd17220928021445047e2009290300052009419b9a0110ff170b422088530541000b2106", "41e8056a411810fd17411810fd17220928021445047e2009290300052009419b9a0110ff170b422088530541000b2106"),
        ("read from instead of target type", "02402008411510fd174108", "02402008411510fd174104"),
        ("skip type zero", "41086a410410fd17410410fd1728020041004e", "41086a410410fd17410410fd1728020041004a"),
        ("shift the type map", "41f0036a", "41f4036a"),
        ("reject type index zero", "480541000b450d00410021040c040b0240", "4c0541000b450d00410021040c040b0240"),
        ("read the type again as the component", "02402008411510fd174110", "02402008411510fd174108"),
        ("shift the component map", "4188046a", "418c046a"),
        ("reject component zero", "480541000b450d00410021040c040b0b", "4c0541000b450d00410021040c040b0b"),
        ("skip an alternative", "200e4201", "200e4202"),
        ("reject a completed scan", "410121040c00", "410021040c00"),
    ], goal="runs_start*")
