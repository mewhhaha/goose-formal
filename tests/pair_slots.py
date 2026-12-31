"""The capture table probes a pair of signed keys and stops at the first match."""
import json

from changes import checked_rows, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from loop_cases import cases, cells
from node_origins import source_literals


def inputs(rows, slots, fn=0, symbol=0):
    def word(value):
        return value % (1 << 64)

    pairs = cells(*([word(f), word(s)] for f, s in rows))
    values = cells(*([word(v)] for v in slots))
    return pairs, values, word(fn), word(symbol)


def pair_slots():
    yield inputs([], []), False, None
    yield inputs([], [0]), True, 0
    yield inputs([], [-1]), True, 0
    yield inputs([(1, 0)], [1, 1, 1, 1], 1, 0), True, 3
    yield inputs([(1, 1), (1, 0)], [2, 0, 0, 1], 1, 0), True, 0
    yield inputs([(0, 2), (1, 2)], [2, 1, 2, 2], 1, 2), True, 2
    yield inputs([], [8, -1, 8, 8], -1, 0), True, 1
    yield inputs([(0, 0)], [1, 7]), True, 0
    yield inputs([(0, 1)], [1, 0]), True, 1
    yield inputs([(1, 0)], [1, 1]), None, None
    yield inputs([(0, 0)], [2, 0]), None, None
    yield inputs([(0, 1)], [1, 2]), None, None
    for a, b in [(1_000_003, 0), (0, 16_777_619)]:
        limit = ((1 << 63) - 1) // (a or b)
        for k in (0, 1, -1, limit - 1, -limit + 1, limit, -limit, limit + 1, -limit - 1,
                  (1 << 63) - 1, -(1 << 63)):
            fn, sym = (k, 0) if a else (0, k)
            ok = abs(k) <= limit
            slot = ((fn * a) ^ (sym * b)) & 7
            yield inputs([], [0] * 8, fn, sym), ok, slot if ok else None


def check_source(folder):
    ir, root, cap = checked_rows(folder)
    name = cap.evidence["function"]
    assert name == "cg_capture_pair_slot"
    source_literals(folder, cap, [
        (name, b"var slot = ((function * ", b"1000003", b"1000004"),
        (name, b"var slot = ((function * 1000003) ^ (symbol * ", b"16777619", b"16777620"),
    ])
    reject_body_uses(folder, 24)
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values()
             if n["kind"] in (12, 18, 19, 22)]
    assert len(edits) == 32
    reject_ir(ir, root, edits, general=cap.evidence.get("general", False))


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    check_source(folder)
    cases(ClosedBook((folder / "Proof.bendtt").read_text()), pair_slots)
    # This first execution step matches the complete instruction list.
    reject_wasm(folder, receipt, [
        ("take the mask length from captures", "02402000419d0610fd17419601", "02402000419d0610fd17418601"),
        ("keep the length as the mask", "42017d2104", "42007d2104"),
        ("change the function multiplier", "42c3843d", "42c4843d"),
        ("add the function multiplier", "42c3843d7e", "42c3843d7c"),
        ("change the symbol multiplier", "4293838008", "4294838008"),
        ("subtract the symbol multiplier", "42938380087e", "42938380087d"),
        ("merge the products with or", "85200483", "84200483"),
        ("combine the first probe and mask with or", "832105230b", "842105230b"),
        ("take the first slot from captures", "03402000419d0610fd17419601", "03402000419d0610fd17418601"),
        ("let the slot equal the table length", "5a044041ec05", "56044041ec05"),
        ("halve the slot stride", "2006a72005a74103", "2006a72005a74102"),
        ("treat a negative slot as occupied", "55450d01", "56450d01"),
        ("repeat on an empty slot", "0d012000", "0d002000"),
        ("use slots for the capture header", "4186016a", "4196016a"),
        ("drop equality from the second slot bound", "20074220885a", "200742208856"),
        ("keep the one-based capture index", "2903004201", "2903004200"),
        ("allow the first capture past the table", "220720064220885a", "2207200642208856"),
        ("shorten a capture row", "41186c6a", "41106c6a"),
        ("compare the stored function to the symbol", "2903002001", "2903002002"),
        ("reverse the function match", "520d00200a", "510d00200a"),
        ("read the first word for both keys", "41086a4108", "41006a4108"),
        ("compare the stored symbol to the function", "2903002002", "2903002001"),
        ("reverse the symbol match", "520d002009", "510d002009"),
        ("continue after a matched pair", "240b0c02", "240b0c00"),
        ("skip a slot on collision", "20054201", "20054202"),
        ("use or for the next probe", "8321050c00", "8421050c00"),
        ("stop at the first collision", "21050c00", "21050c01"),
        ("return the mask instead of the slot", "20052103", "20042103"),
    ], goal="runs_loop0_started")
