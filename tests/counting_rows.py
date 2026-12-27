"""A counted walk followed by a whole-row return."""
import json
from pathlib import Path
import runpy
import tempfile

from changes import checked_rows, reject_wasm
from trusted import capture, kernel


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


def budgets(folder, receipt):
    book = (folder / "Proof.bendtt").read_text()
    entry, = json.loads((folder / "capture.json").read_bytes())["functions"]

    def audit(function):
        kernel.exact_checks(book, receipt["signature"], receipt["wasm"], None, None,
                            limits=capture.query_loops([function]), partial=True)

    audit(entry)
    # A well-formed alternate limit must fail the saved execution statement.
    for limit in (["literal", 10], ["sum", ["literal", 1], entry["loops"][0]["limit"]]):
        try:
            audit({**entry, "loops": [{"limit": limit, "loops": []}]})
        except ValueError as exc:
            assert "unexpected Target_3a_execution statement" in str(exc), exc
        else:
            raise AssertionError("an altered round limit reused a proof")


def scope(folder, receipt):
    captured = capture.replay_rows(folder)
    cli = runpy.run_path(str(Path(__file__).resolve().parents[1] / "gooxedo"))
    verify = cli["audit_result_scope"]
    verify(receipt, captured)
    name = "25-byte TypeBinding" if receipt["function"] == "check_binding_at" else "41-byte CheckInterval"
    assumptions = [s for s in receipt["assumptions"] if name not in s]
    assert len(assumptions) + 1 == len(receipt["assumptions"])
    assert not any("16-byte cursor" in s for s in receipt["assumptions"])
    for key, changed in (("assumptions", assumptions), ("excluded", [])):
        try:
            verify({**receipt, key: changed}, captured)
        except ValueError as exc:
            assert f"record result {key} mismatch" in str(exc), exc
        else:
            raise AssertionError(f"weakened {key}")
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "receipt.json"
        path.write_text(json.dumps({**receipt, "format": 7}))
        try:
            cli["audit_archive"](path, True, False)
        except ValueError as exc:
            assert "a loop returning a record requires a format 8 receipt" in str(exc), exc
        else:
            raise AssertionError("downgraded record result")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["partial"] and receipt["general"] and "total" not in receipt["checks"]
    controls(folder)
    scope(folder, receipt)
    budgets(folder, receipt)
    reject_wasm(folder, receipt, changes(receipt["signature"]["built"]["bytes"]), "BACKEND.runs")
