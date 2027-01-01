"""A counted walk followed by a whole-row return."""
import json
import sys

from built_records import result_scope
from changes import checked_rows, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from step_entries import outcome, rows
from trusted import capture, contracts, kernel


def changes(width):
    size, short = f"{width:02x}", f"{width - 1:02x}"
    return [
        ("guard on the link", "20044200530d01", "20044200570d01"),
        ("wrong limit", "20052002590d01", "20052004590d01"),
        ("extra iteration", "20052002590d01", "20052002550d01"),
        ("wrong next field", "41106a410810fd17", "41086a410810fd17"),
        ("step of two", "200542017c2105", "200542027c2105"),
        ("return row stride", f"2005a72004a741{size}", f"2005a72004a741{short}"),
        ("source offset", f"200741{size}10fd1741{size}fc", f"200741016a220741{size}fc"),
        ("destination offset", f"200341{size}10fd172007", "200341016a22032007"),
        ("short copy", f"41{size}fc0a0000", f"41{short}fc0a0000"),
        ("return input pointer", "0c000b20030b", "0c000b20010b"),
    ]


def controls(folder):
    ir, root, original = checked_rows(folder)
    entry, = original.evidence["functions"]
    key = 56 if entry["function"] == "check_binding_at" else 66
    assert entry["loops"] == [{"limit": ["rows", 0, key], "loops": []}]
    assert original.reading == "+"
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 28)
    test = nodes[loop["left"]]
    advance, count = kernel.siblings(nodes[loop["right"]]["first"], nodes)
    access = nodes[nodes[advance["right"]]["left"]]
    ret = nodes[loop["next"]]
    result = nodes[ret["first"]]
    assert ret["kind"] == 33 and result["kind"] == 22
    # Always select the general reader. The old counter-and-shift
    # reader would reject even the unchanged source.
    bad = [
        (test, "integer", 53), (nodes[test["right"]], "integer", 41),
        (count, "integer", 36), (nodes[count["right"]], "integer", 2),
        (nodes[advance["right"]], "type_id", 4), (access, "type_id", 5),
        (ret, "symbol", -1), (result, "integer", 1), (result, "type_id", 5),
        (result, "coerced_type", 5), (nodes[result["left"]], "type_id", 5),
        (nodes[result["right"]], "symbol", -1),
    ]
    for node, field, wrong in bad:
        prior = node[field]
        assert prior != wrong
        node[field] = wrong
        try:
            capture.capture_root(ir, root, general=True)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted altered IR at {node['id']}.{field}")
        finally:
            node[field] = prior
    kernel.audit_built(original.evidence)
    kernel.projected_fields(original.evidence, original.projected)
    # The independent projection must not justify a full row from a
    # scalar return or from a field of an unrelated receiver.
    saved = {n["id"]: n for n in original.evidence["nodes"]}
    receiver = nodes[nodes[nodes[result["left"]]["left"]]["left"]]
    edits = [(ret, "symbol", -1), (result, "type_id", 5), (receiver, "symbol", -1)]
    for node, field, wrong in edits:
        n = saved[node["id"]]
        prior, n[field] = n[field], wrong
        try:
            kernel.projected_fields(original.evidence, original.projected)
        except ValueError as exc:
            assert "inconsistent projected record fields" in str(exc), exc
        else:
            raise AssertionError("unjustified whole-row read")
        finally:
            n[field] = prior
    print("Rejected", len(bad), "changes to checked IR and", len(edits), "to the projection")


def cases(book, size):
    limit = sys.getrecursionlimit()
    fuel, nodes = book.fuel, book.nodes
    low, high = -(1 << 63), (1 << 63) - 1
    fault = wrap("Semantics_3a_Fault")
    entries = [
        # Links, first, signed index, permission (None for fault), selected row.
        ((), 0, 0, False, None), ((-1,), -1, 0, False, None),
        ((-1,), 1, 0, False, None), ((-1,), 1, 1, False, None),
        ((-1,), 0, low, True, 0), ((-1,), 0, -1, True, 0),
        ((-1,), 0, 0, True, 0), ((-1,), 0, 1, False, None),
        ((1,), 0, 1, False, None), ((0,), 0, 1, True, 0),
        ((0,), 0, 2, None, None), ((0,), 0, high, None, None),
        # A bad outgoing link matters only when followed.
        ((1, -1, 9), 0, 1, True, 1), ((1, -1, 9), 0, 2, False, None),
        ((1, 9, -1), 0, 1, True, 1), ((1, 9, -1), 0, 2, False, None),
        ((2, -1, 1), 0, 2, True, 1), ((2, 0, 1), 2, 3, True, 2),
        ((2, 0, 1), 2, 4, None, None)]
    try:
        sys.setrecursionlimit(max(limit, 20_000))
        for links, first, index, admitted, chosen in entries:
            table = []
            for j, link in enumerate(links):
                extra = [13 + j, -27 - j] if size == 41 else []
                row = [low + j, high - j, link, *extra, j & 1]
                table.append([x % (1 << 64) for x in row])
            args = rows(*(rows(*row) for row in table)), first % (1 << 64), index % (1 << 64)
            condition = fault if admitted is None else wrap(
                "Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(admitted))))
            value = fault
            if chosen is not None:
                fields = wrap("Semantics_3a_EmptyRecord")
                row = table[chosen]
                for key, number in reversed(list(enumerate(row))):
                    if key == len(row) - 1:
                        atom = wrap("Semantics_3a_Bit", wrap(str(bool(number))))
                    else:
                        atom = wrap("Semantics_3a_Word", number)
                    fields = wrap("Semantics_3a_Field", key, atom, fields)
                value = wrap("Semantics_3a_Good", fields)
            for name, expected in (("Requires_3a_entry", condition), ("Capture_3a_tree", value)):
                book.fuel, book.nodes = fuel, nodes
                got = outcome(book, args, name)
                want = book.quote(expected)
                assert got == want, (links, first, index, name, got.pretty(), want.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", len(entries), "counted walks including failed final reads and exhausted cycles")


def budgets(folder, receipt, examples):
    book = (folder / "Proof.bendtt").read_text()
    data = json.loads((folder / "capture.json").read_bytes())
    entry, = data["functions"]
    rules = contracts.read_contracts(folder / "contracts.json", data)

    def audit(function):
        kernel.exact_checks(book, receipt["signature"], receipt["wasm"], rules, None,
                            limits=capture.query_loops([function]))

    audit(entry)
    examples(ClosedBook(book))
    # A well-formed alternate limit must fail the saved execution statement.
    for limit in (["literal", 10], ["sum", ["literal", 1], entry["loops"][0]["limit"]]):
        try:
            audit({**entry, "loops": [{"limit": limit, "loops": []}]})
        except ValueError as exc:
            assert "unexpected Target_3a_execution statement" in str(exc), exc
        else:
            raise AssertionError("an altered round limit reused a proof")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["general"] and "partial" not in receipt
    assert {"satisfiable", "total"} <= set(receipt["checks"])
    controls(folder)
    size, name = (25, "TypeBinding") if receipt["function"] == "check_binding_at" else (41, "CheckInterval")
    result_scope(folder, receipt, size, name)
    budgets(folder, receipt, lambda book: cases(book, receipt["signature"]["built"]["bytes"]))
    reject_wasm(folder, receipt, changes(receipt["signature"]["built"]["bytes"]), "BACKEND.runs")
