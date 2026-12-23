"""Check the real table bindings as well as which rows/columns changed."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel

ROOT = Path(__file__).resolve().parents[1]
CHANGES = {
    "visit_nodes": [
        ("lose the back edge", "21040c000b0b42", "21040c010b0b42"),
        ("follow the key instead", "41086a29030021040c00", "41006a29030021040c00"),
        ("skip the hit", "4201520d00", "4201510d00"),
        ("store the ID instead", "2006370300", "2001370300"),
    ],
    "visit_from": [
        ("skip the walk", "4200530d01", "4200590d01"),
        ("lose the back edge", "21060c000b0b42", "21060c010b0b42"),
        ("change the stop tag", "4201520d00", "4202520d00"),
        ("store the ID instead", "2008370300", "2001370300"),
    ],
    "copy_width": [
        ("write through read-only header", "41046a280200", "41006a280200"),
        ("overwrite key instead", "41086a2102", "41006a2102"),
        ("store the row number", "2003370300", "2001370300"),
    ],
    "read_node": [
        ("target the read-only array", "41046a280200", "41006a280200"),
        ("read the wrong column", "41086a2903002102", "41006a2903002102"),
        ("overwrite the first column", "41086a2106", "41006a2106"),
    ],
    "read_if": [
        ("lose the returned update", "41046a280200", "41006a280200"),
        ("wrong skipped result", "420021030c00", "420121030c00"),
        ("use id as the returned word", "200421030c01", "200121030c01"),
    ],
    "read_else": [
        ("write through the original array", "41046a280200", "41006a280200"),
        ("wrong early return", "200121030c01", "420121030c01"),
        ("return input instead of the nested answer", "200421030c00", "200121030c00"),
    ],
}


def reject_bindings(folder, record):
    args = (record["wasm"], record["signature"], record["function"], record["contracts"])
    kernel.audit(folder, *args)
    proof = (folder / "Proof.bendtt").read_text()
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(folder, Path(work) / "changed"))
        # Globals add explicit proof arguments before the physical addresses.
        n = len(record["signature"].get("globals", []))
        # A recursive query also names its own function before the rows.
        call = "Target_3a_recursion " if "recursive" in record["wasm"] else ""
        cases = [
            ("Target_3a_inputs", f"Wasm_3a_Header, (x{7+n}", f"Wasm_3a_Header, (x{5+n}", "Target.inputs"),
            ("Target_3a_inputs", "Wasm_3a_ReadOnly", "Wasm_3a_Reserved", "Target.inputs"),
            ("Target_3a_execution", f"x{8+n} {call}x1 (", f"x{8+n} {call}x0 (", "Target_3a_execution"),
            ("Target_3a_execution", "(Semantics_3a_table x0)", "(Semantics_3a_table x1)", "Target_3a_execution"),
        ]
        if record["function"].startswith("visit_") or record["function"] in ("cg_byte_record", "mark_chain", "closed"):
            cases.append(("Target_3a_execution", "Semantics_3a_blank)) x0)",
                          "Semantics_3a_blank)) x1)", "Target_3a_execution"))
        for label, old, new, error in cases:
            start = proof.index("\n" + label + " :")
            at = proof.index(old, start)
            assert at < proof.index("\n", proof.index("\n", start + 1) + 1)
            (case / "Proof.bendtt").write_text(proof[:at] + new + proof[at + len(old):])
            try:
                kernel.audit(case, *args)
            except ValueError as exc:
                assert error in str(exc), exc
            else:
                raise AssertionError(f"accepted altered frame in {label}")
    print("Rejected", len(cases), "changes to header, role or execution bindings")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    ir, root, captured = checked_rows(folder)
    assert captured.revision == 1
    assert [f["table"].get("revise", False) for f in captured.fields] == [False, True]
    assert any("pairwise disjoint" in part for part in record["assumptions"])
    nodes = ir["nodes"]
    store, = [n for n in nodes.values() if n["kind"] == 36 and nodes[n["left"]]["kind"] == 21]
    member = nodes[store["left"]]
    index = nodes[member["left"]]
    header = nodes[nodes[index["left"]]["left"]]
    reject_ir(ir, root, [
        (header, "symbol", captured.projected["fields"][0]),
        (member, "symbol", captured.tables[0]["fields"][0]),
        (index, "type_id", header["type_id"]),
        (ir["types"][header["type_id"]], "flags", 4),
    ])
    if name.startswith("visit_"):
        walk = [f for f in captured.evidence["functions"] if "walk" in f]
        assert len(walk) == (2 if name == "visit_from" else 1)
        assert all(f["walk"] == [f["slots"][0], 0] for f in walk)
        update, = [n for n in nodes.values() if n["kind"] == 36 and n is not store]
        cursor = nodes[update["left"]]
        link = nodes[update["right"]]
        reject_ir(ir, root, [
            (cursor, "type_id", 4), (update, "integer", 37), (link, "type_id", 1),
            (nodes[link["left"]], "right", cursor["next"]),
        ])
    if name in ("read_node", "visit_nodes", "visit_from"):
        reject_bindings(folder, record)
    if name in ("read_if", "read_else"):
        tail, = [nodes[n["first"]] for n in nodes.values() if n["kind"] == 33
                 and n["symbol"] == nodes[root]["symbol"] and nodes[n["first"]]["kind"] == 20]
        receiver = nodes[tail["first"]]
        reject_ir(ir, root, [
            (tail, "type_id", 1), (tail, "next", receiver["id"]),
            (receiver, "symbol", nodes[receiver["next"]]["symbol"]),
        ])
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    cases = CHANGES[name]
    if name == "visit_from":
        # Changing the initial signed test also changes the loop entry.
        reject_wasm(folder, record, cases[:1], "enter")
        cases = cases[1:]
    reject_wasm(folder, record, cases, "simulate" if name.startswith("visit_") else "Target.execution")


def verify():
    cli = ROOT / "gooxedo"
    source = ROOT / "examples/table_roles"
    output = subprocess.check_output(
        [cli, "batch", source / "roles.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([cli, "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        check(module.parent / f"function-{row['root']}")
