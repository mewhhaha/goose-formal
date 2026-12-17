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
        for label, old, new, error in [
            ("Target_3a_inputs", "Wasm_3a_Header, (x7", "Wasm_3a_Header, (x5", "Target.inputs"),
            ("Target_3a_inputs", "Wasm_3a_ReadOnly", "Wasm_3a_Reserved", "Target.inputs"),
            ("Target_3a_execution", "x8 x1 (", "x8 x0 (", "Target_3a_execution"),
            ("Target_3a_execution", "(Semantics_3a_table x0)", "(Semantics_3a_table x1)", "Target_3a_execution"),
        ]:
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
    print("Rejected aliased headers, an invalid role, the wrong working table and a lost input field")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    ir, root, captured = checked_rows(folder)
    assert captured.revision == 1
    assert [f["table"].get("revise", False) for f in captured.fields] == [False, True]
    assert any("pairwise disjoint" in part for part in record["assumptions"])
    nodes = ir["nodes"]
    store, = [n for n in nodes.values() if n["kind"] == 36]
    member = nodes[store["left"]]
    index = nodes[member["left"]]
    header = nodes[nodes[index["left"]]["left"]]
    reject_ir(ir, root, [
        (header, "symbol", captured.projected["fields"][0]),
        (member, "symbol", captured.tables[0]["fields"][0]),
        (index, "type_id", header["type_id"]),
        (ir["types"][header["type_id"]], "flags", 4),
    ])
    if name == "read_node":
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
    reject_wasm(folder, record, CHANGES[name])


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
