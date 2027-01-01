"""Check callers of writers whose proofs are written automatically."""
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel

# Changes of the compiled caller. Its callees stay as compiled.
CASES = {
    "cg_restore_publications": [
        ("write instead of the read", "200110e50e", "200110e60e"), ("another opcode", "2108412421092008", "2108412321092008"),
        ("another operand", "2108410b21092008", "2108410c21092008"), ("a mark of zero ignored", "4200530d00", "4201530d00"),
        ("bytes into the events", "41056a410410fd17", "41006a410410fd17"),
    ],
    "cg_sp_dropnode": [
        ("the inner writer gets the tree", "20002001200310a511", "20002002200310a511"), ("write instead of the read", "200310e50e", "200310e60e"),
        ("another opcode", "4129210d", "4128210d"), ("another offset", "4110210d", "4118210d"),
        ("bytes into the events", "200310e50e200041e90210fd1741056a", "200310e50e200041e90210fd1741006a"),
    ],
    # The last call goes to one of two functions, whose numbers stand in the other record.
    "cg_sp_call_newnode": [
        ("write instead of a read", "2001420010e50e", "2001420010e60e"), ("another operand", "2001420110e50e", "2001420210e50e"),
        ("the unchecked function", "41cc046a", "41f4036a"), ("another limit for short numbers", "20114280015a0d002009210b", "20114281015a0d002009210b"),
        ("bytes into the events", "41056a410410fd17410410fd172802002109", "41006a410410fd17410410fd172802002109"),
    ],
    "cg_sp_call_2": [
        ("write instead of a read", "2001420010e50e", "2001420010e60e"), ("another operand", "2001420110e50e", "2001420210e50e"),
        ("the right operand twice", "2001200210e50e", "2001200310e50e"), ("the unchecked function", "42101a20052115", "42101a20042115"),
        ("bytes into the events", "41056a410410fd17410410fd17280200210d", "41006a410410fd17410410fd17280200210d"),
    ],
    "cg_sp_call_delete": [
        ("write instead of a read", "2001420010e50e", "2001420010e60e"), ("another operand", "2001200310e50e", "2001200410e50e"),
        ("the unchecked function", "41dc046a", "4184046a"), ("another limit for short numbers", "20144280015a0d00200c210e", "20144281015a0d00200c210e"),
        ("bytes into the events", "41056a410410fd17410410fd17280200210c", "41006a410410fd17410410fd17280200210c"),
    ],
}


def written(evidence, target):
    """The audit refuses to take another record for the written one."""
    root = evidence["functions"][0]
    groups = [(0, record["observed"]) for record in capture.projected_records(root)]
    kernel.audit_procedure(evidence, root, root["emission"], groups, target)
    right = {k: v for k, v in root["emission"].items() if k != "written"}
    for effect in [right, *({**right, "written": other} for other in (0, 2, -1, None, True))]:
        try:
            kernel.audit_procedure(evidence, {**root, "emission": effect}, effect, groups, target)
        except ValueError as error:
            assert "emission procedure" in str(error), error
        else:
            raise AssertionError(f"accepted {effect.get('written')} for the written record")


def span_inputs(book, name):
    """Check each bounded slot and the complete event and byte prefixes."""
    from proof_terms import wrap
    from stack_scan import table
    from step_entries import outcome, rows

    limit = sys.getrecursionlimit()
    fuel, nodes = book.fuel, book.nodes
    delete = name == "cg_sp_call_delete"
    before = (99, 7, 33)

    def evaluate(args, expression):
        book.fuel, book.nodes = fuel, nodes
        return outcome(book, args, expression)

    def allowed(args, yes):
        actual = evaluate(args, "Requires_3a_entry")
        expected = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(yes))))
        assert actual == book.quote(expected), (name, args, actual.pretty())

    def arguments(checked):
        body = table(before), wrap("True"), rows(65, 4), 2
        end = wrap(str(checked)), 6
        # The module has both targets for the delete operation.
        # The other caller gets those targets as scalar arguments.
        return ((127, 128, *body, 1, 128, 4, *end) if delete else
                (*body, 1, 128, 127, 128, *end))

    try:
        sys.setrecursionlimit(max(limit, 40_000))
        for checked in (False, True):
            args = arguments(checked)
            allowed(args, True)

            # The first two slots are parameters. Both instructions
            # still advance the position recorded for a later local.
            code = [65, 4, 32, 0]
            if checked:
                code.extend((32, 1))
            code.extend((32, 1))
            events = [before, (len(code), 128, 32)]
            code.extend((32, 128, 1))
            if delete:
                events.append((len(code), 4, 32))
                code.extend((32, 4))
            if checked:
                events.append((len(code), 6, 32))
                code.extend((32, 6, 16, 128, 1))
            else:
                code.extend((16, 127))

            fields = ((0, wrap("Semantics_3a_Table", table(*events))),
                      (1, wrap("Semantics_3a_Bit", wrap("True"))),
                      (2, wrap("Semantics_3a_Buffer", rows(*code), rows())),
                      (25, wrap("Semantics_3a_Word", 2)))
            record = wrap("Semantics_3a_EmptyRecord")
            for key, value in reversed(fields):
                record = wrap("Semantics_3a_Field", key, value, record)
            actual = evaluate(args, "Capture_3a_tree")
            assert actual == book.quote(wrap("Semantics_3a_Good", record)), (name, checked, actual.pretty())

        # At each local read vary only its slot. The call target itself
        # can exceed the signed 32-bit limit.
        args = arguments(True)
        for place in ((6, 7, 8, 10) if delete else (4, 5, 9)):
            for value in (-(1 << 31) - 1, -(1 << 31), (1 << 31) - 1, 1 << 31):
                trial = (*args[:place], value % (1 << 64), *args[place + 1:])
                allowed(trial, -(1 << 31) <= value < 1 << 31)
        for checked in (False, True):
            args = arguments(checked)
            target = int(checked) + (0 if delete else 6)
            allowed((*args[:target], (1 << 64) - 1, *args[target + 1:]), True)
        # Both contracts require at to fit even on the unchecked path.
        allowed((*arguments(False)[:-1], 1 << 31), False)
    finally:
        sys.setrecursionlimit(limit)


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "total", "satisfiable", "calls", "execution", "compiled"} <= receipt["checks"].keys()
    if receipt["function"] in ("cg_sp_call_delete", "cg_sp_call_2"):
        from closed_terms import ClosedBook
        span_inputs(ClosedBook((folder / "Proof.bendtt").read_text()), receipt["function"])
    ir, root, body = checked_rows(folder)
    nodes, fields, emission = ir["nodes"], body.records[body.written]["fields"], body.emission
    assert emission["procedure"] and not emission["stores"]
    evidence, changes = json.loads((folder / "capture.json").read_bytes()), []
    # The written record can stand behind others that are only read.
    place = body.record_positions[body.written] if len(body.records) > 1 else 0
    record = {int(symbol) for symbol, use in evidence["symbols"].items() if use["owner"] == root and use["slot"] == place}
    # Another field may not take the place of the code that a call writes to.
    for node in nodes.values():
        if node["symbol"] == fields[emission["code"]]:
            owner = node
            while owner["left"] in nodes:
                owner = nodes[owner["left"]]
            if owner["symbol"] not in record:
                continue
            changes += [(node, "symbol", fields[emission["events"]]), (node, "left", -1)]
    assert changes
    if len(body.records) > 1:
        written(evidence, receipt["wasm"])
    reject_ir(ir, root, changes)
    subprocess.run(["node", Path(__file__).with_name("emission_calls.mjs"), folder], check=True)
    reject_wasm(folder, receipt, CASES[receipt["function"]], "same")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    check(Path(sys.argv[1]).resolve())
