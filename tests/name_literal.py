"""Check the packed Token copy, two appends and Node update in check_name_literal."""
import copy
import json
import sys

from changes import changed_steps, checked_rows, reject_body_uses, reject_ir, reject_wasm
from closed_terms import ClosedBook
from image_owner import atom, bit, pair
from step_entries import MINUS_ONE, outcome, rows
from trusted import kernel, syntax


def source(folder):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    reject_body_uses(folder, 35)
    fields = {f["name"]: f for f in body.projected["observed"]}
    tokens = fields["tokens"]["table"]
    assert tokens["stride"] == 32
    columns = {c["name"]: c for c in tokens["columns"]}
    source = columns["source"]
    assert (source["offset"], source["type"], columns["kind"]["offset"], columns["flags"]["offset"]) == (28, 7, 30, 31)
    local = nodes[nodes[nodes[root]["right"]]["first"]]
    assert local["kind"] == 10 and local["type_id"] == tokens["row"]
    kind = nodes[local["next"]]
    start = nodes[kind["next"]]
    length = nodes[start["next"]]
    difference = nodes[length["right"]]
    stores = [n for n in nodes.values() if n["kind"] == 36]
    assert len(stores) == 4 and difference["kind"] == 19 and difference["integer"] == 22
    data = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    unit = body.evidence["functions"][0]["source"]
    assert data[unit].count(b"text.text_len = text.end -") == 1
    data[unit] = data[unit].replace(b"text.text_len = text.end -", b"text.text_len = text.end +")
    try:
        syntax.check_syntax(body.evidence, body.checked_rows, data)
    except ValueError as exc:
        assert "differs from" in str(exc), exc
    else:
        raise AssertionError("accepted stale source for the token span")
    reject_ir(ir, root, [
        (local, "flags", 0), (ir["types"][tokens["row"]], "size", 31),
        (ir["types"][source["type"]], "size", 1), (nodes[tokens["fields"][source["ordinal"]]], "type_id", 6),
        (nodes[kind["right"]], "type_id", 7), (difference, "integer", 21),
        (nodes[start["right"]], "symbol", nodes[difference["left"]]["symbol"]),
        *((store, "integer", 35) for store in stores),
    ])


def entries(book):
    """Check both signed limits of the span and the two overflow directions."""
    mask = (1 << 32) - 1
    low, high = -(1 << 31), (1 << 31) - 1
    original = rows(1, 2, 3, 4)
    node = rows(0, 0, 14, 2, *([mask] * 6), 12, *([mask] * 3))
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for left, right in ((0, 1), (21, 7), (0, high), (0, low), (low, 0), (1, low)):
            token = [19, left & mask, right & mask, 72, 81, 103, 65535, 29, 253]
            table = [original, rows(*token)]
            for index in (1, 2, MINUS_ONE):
                args = rows(*table), rows(original), index
                length = right - left
                valid = index == 1 and low <= length <= high
                book.fuel, book.nodes = fuel, size
                test = outcome(book, args, "Requires_3a_entry")
                # A missing index short-circuits the range test. When the
                # index exists, an overflowing checked subtraction faults.
                entry = atom("Fault") if index == 1 and not valid else atom("Good", bit(valid))
                assert test == book.quote(entry), (left, right, index, test.pretty())
                want = atom("Fault")
                if valid:
                    copied = token[:]
                    copied[3], copied[4], copied[7] = left & mask, length & mask, 4
                    nodes = atom("Field", 4, atom("Table", rows(original, node)), atom("EmptyRecord"))
                    fields = atom("Field", 3, atom("Table", rows(*table, rows(*copied))), nodes)
                    want = atom("Good", pair(atom("Word", 1), fields))
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, "Capture_3a_tree", guard=True)
                assert got == book.quote(want), (left, right, index, got.pretty(), book.quote(want).pretty())
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size


CHANGES = [
    ("index test", "200120034220885a", "2001200342208856"),
    ("token stride", "2001a74105746a", "2001a74104746a"),
    ("token copy", "4120fc0a000020064120", "411ffc0a000020064120"),
    ("kind offset", "411e6a410110fd17", "411f6a410110fd17"),
    ("literal kind", "4104210820074101", "4103210820074101"),
    ("text start", "41106a410410fd172107", "41146a410410fd172107"),
    ("text length", "2802006b21082007", "2802006a21082007"),
    ("saved count", "41016a210842202104", "41026a210842202104"),
    ("token append", "4120fc0a00002009", "411ffc0a00002009"),
    ("node kind", "2000420e200310", "2000420f200310"),
    ("node stride", "2003a74106746a", "2003a74105746a"),
    ("type offset", "41306a410410fd17", "41346a410410fd17"),
    ("string type", "410c210720064104", "410b210720064104"),
]


def check(folder):
    source(folder)
    entries(ClosedBook((folder / "Proof.bendtt").read_text()))
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "certified", "execution", "satisfiable"} <= receipt["checks"].keys()
    assert receipt["wasm"]["procedure"]["rows"] == [[12, 1], [16, 1]]
    for wrong in ([[12, 1]], [[16, 1]], [[12, 2], [16, 1]]):
        target = copy.deepcopy(receipt["wasm"])
        target["procedure"]["rows"] = wrong
        try:
            kernel.audit(folder, target, receipt["signature"], receipt["function"], receipt.get("contracts"))
        except ValueError as exc:
            assert str(exc) == "unexpected Target.inputs argument binding in BendTT", exc
        else:
            raise AssertionError(f"accepted reservation {wrong}")
    reject_wasm(folder, receipt, CHANGES, goal="same")
    changed_steps(folder, receipt, CHANGES, allow_abort=True, oracle="name_literal.mjs")
