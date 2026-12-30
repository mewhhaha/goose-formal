"""The literal in a symbol lookup has the same length on every visit."""
import json
import sys

from changes import checked_rows, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from loop_cases import cells, seq
from proof_terms import wrap
from step_entries import outcome
from trusted import capture


MARKER = b"GP_COMPILER_PARALLEL_MARKER"
GLOBAL = 2


def arguments(text=MARKER, tokens=((0, 27),), symbols=((0, GLOBAL),)):
    return (seq(text), cells(*([0, a % (1 << 32), b % (1 << 32)] for a, b in tokens)),
            cells(*([index % (1 << 64), 0, 0, 0, 0, flags] for index, flags in symbols)))


def cases():
    yield arguments(b"", (), ()), True, False
    yield arguments(symbols=()), True, False
    for flags in (0, 1, 4, 5):
        yield arguments(symbols=((0, flags),)), True, False
    for flags in (2, 3, 6, 7):
        yield arguments(symbols=((0, flags),)), True, True
    for index in (-1, 1, 1 << 32, -(1 << 63)):
        yield arguments(symbols=((index, GLOBAL),)), True, False
    yield arguments(b"/" + MARKER + b"!", ((1, 28),)), True, True
    for i, byte in enumerate(MARKER):
        wrong = bytearray(MARKER)
        wrong[i] = byte ^ 1
        yield arguments(wrong), True, False
    # The first token cannot supply the iteration budget of the second.
    for size in (0, 1, 26, 27, 28):
        for flags in (0, GLOBAL):
            yield arguments(MARKER + b"_", ((0, size), (0, 27)), ((0, flags), (1, GLOBAL))), True, True
    yield arguments(MARKER.lower() + MARKER, ((0, 27), (27, 54)), ((0, GLOBAL), (1, GLOBAL))), True, True
    yield arguments(b"", ((99, 125),)), True, False
    yield arguments(b"", ((99, 126),)), False, None
    yield arguments(MARKER[:-1]), False, None
    yield arguments(tokens=((-1, 26),)), False, None
    # A skipped name needs no readable byte span. The guard checks all
    # eligible names even if the actual scan returns on an earlier hit.
    yield arguments(tokens=((0, 27), (1, 28)), symbols=((0, GLOBAL), (1, GLOBAL))), False, True
    yield arguments(tokens=((0, 27), (1, 28)), symbols=((1, 0), (0, GLOBAL))), True, True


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
            book.fuel, book.nodes = fuel, size
            want = wrap("None") if answer is None else wrap("Some", wrap(str(answer)))
            got = book.quote(book.invoke("Model_3a_run", args))
            assert got == book.quote(want), (count, "Model", answer, got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", count, "symbol scans, entry conditions and extracted answers")


def bounds(folder):
    ir, root, original = checked_rows(folder)
    token, = [r for r in ir["tokens"].values() if r["text"] == f'"{MARKER.decode()}"']
    node, = [n for n in ir["nodes"].values() if n["token"] == token["id"] and n["kind"] == 14]
    reject_ir(ir, root, [(node, "type_id", 5), (node, "kind", 17), (token, "text", r'"GG\x"')], general=True)

    def limit(program):
        _, comparison = program.evidence["functions"]
        loop, = comparison["loops"]
        return loop["limit"], loop["bound"]

    assert limit(original) == (["length", 1], ["literal", 28])
    # Exercise the choice of budget on synthetic IR only. A shorter
    # literal needs one final test after its last character.
    for text in ("", "X", "abc"):
        token["text"] = f'"{text}"'
        assert limit(capture.capture_root(ir, root, general=True)) == (["length", 1], ["literal", len(text) + 1])
    token["kind"] = 3
    assert limit(capture.capture_root(ir, root, general=True))[0] == ["length", 0]


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    reject_body_uses(folder, 29)
    bounds(folder)
    closed(ClosedBook((folder / "Proof.bendtt").read_text()))
    # The first execution lemma uses the complete instruction list.
    # Each edit already fails there, before the loop induction.
    reject_wasm(folder, receipt, [
        ("start on the second symbol", "4200210c", "4201210c"),
        ("read past the last symbol", "5a0d012005", "560d012005"),
        ("advance by the wrong symbol stride", "41f0006c", "41f1006c"),
        ("read the wrong flags", "10fd174128", "10fd174120"),
        ("select the wrong flag", "2903004202", "2903004201"),
        ("merge the flag instead of masking it", "83420051", "84420051"),
        ("skip global symbols", "51047f4101", "52047f4101"),
        ("skip token zero", "530b047f", "570b047f"),
        ("check against the symbol count", "290300200041f60210fd17410c", "290300200041f60210fd174130"),
        ("admit the end token", "42208859", "42208855"),
        ("read from the symbol table", "0b200041f60210fd17410c", "0b200041f60210fd174130"),
        ("ignore an end token access", "5a044041ac29", "56044041ac29"),
        ("halve the token stride", "4105746a", "4104746a"),
        ("subtract the start from itself", "02402008412010fd17410c", "02402008412010fd174108"),
        ("subtract the end from itself", "2802002008412010fd174108", "2802002008412010fd17410c"),
        ("add the endpoints", "2802006b", "2802006a"),
        ("expect 26 bytes", "411b46047f", "411a46047f"),
        ("test names of the wrong length", "46047f2000", "47047f2000"),
        ("begin at the end", "210e2008412010fd174108", "210e2008412010fd17410c"),
        ("end at the start", "210f2008412010fd17410c", "210f2008412010fd174108"),
        ("reject equal endpoints", "562010200e", "5a2010200e"),
        ("reject a marker at the text boundary", "56720440", "5a720440"),
        ("suppress a failed span bound", "72044041ad29", "71044041ad29"),
        ("add byte offsets when packing the view", "7d422086", "7c422086"),
        ("reverse the equal-length test", "510d004100", "520d004100"),
        ("skip the first marker byte", "42002110", "42012110"),
        ("compare an extra byte", "5a0d012009", "560d012009"),
        ("clear the low bit of each byte", "41ff0171", "41fe0171"),
        ("reverse the byte comparison", "2d000046", "2d000047"),
        ("accept mismatched names", "460d004100", "460d004101"),
        ("skip every other byte", "20104201", "20104202"),
        ("reject equal names", "41012102", "41002102"),
        ("lose the successful return", "41012101", "41002101"),
        ("skip every other symbol", "200c4201", "200c4202"),
        ("report success after exhaustion", "41002101", "41012101"),
    ], goal="runs_start*")
