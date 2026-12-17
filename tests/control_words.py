"""Check word opcodes and scaled offsets at both address widths in the real compiler."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted.modulecheck import member
from changes import checked_rows, reject_ir, reject_wasm


OPCODES = {"wc_load": 0x29, "wc_store": 0x37}
NAMES = {*OPCODES, "wa_op"}


def operation(folder, record):
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    opcode = nodes[nodes[nodes[root]["right"]]["first"]]
    guard = nodes[opcode["next"]]
    first = nodes[nodes[guard["right"]]["first"]]
    second = nodes[first["third"]]
    update = nodes[nodes[second["right"]]["first"]]
    reject_ir(ir, root, [
        (opcode, "flags", opcode["flags"] & ~1),
        (first, "next", guard["next"]),
        (second, "left", update["right"]),
        (update, "left", opcode["right"]),
        (update, "next", guard["next"]),
    ])
    if record["wasm"]["optimization"] == 2:
        reject_wasm(folder, record, [
            ("skip first comparison", "42c50053", "42c50057"),
            ("translate one more arithmetic opcode", "42f80055", "42f90055"),
            ("wrong comparison delta", "420b7c", "420c7c"),
            ("wrong arithmetic delta", "42127c", "42117c"),
        ], goal="program")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    assert {"translation", "preservation", "total", "execution", "compiled", "certified"} <= record["checks"].keys()
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    if name == "wa_op":
        return operation(folder, record)
    assert "satisfiable" in record["checks"]
    select, flag, wide, narrow = record["contracts"]["entry"]["requires"]
    assert (select, flag) == ("if", "cg_wide")
    for bound, stride, max_offset in ((narrow, 4, 2**32 - 1), (wide, 8, 2**63 - 1)):
        op, operand, first_excluded = bound
        assert (op, operand) == ("<", "word")
        assert (first_excluded - 1) * stride <= max_offset < first_excluded * stride
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    scales = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 23]
    assert sorted(nodes[s["right"]]["integer"] for s in scales) == [4, 8]
    changes = []
    for scale in scales:
        stride = nodes[scale["right"]]
        changes.extend([(stride, "integer", stride["integer"] * 2),
                        (scale, "integer", 21), (scale, "aux", 4)])
    reject_ir(ir, root, changes)
    if record["wasm"]["optimization"] == 2:
        tag = OPCODES[name]
        reject_wasm(folder, record, [
            ("doubled narrow stride", "200142047e", "200142087e"),
            ("doubled wide stride", "200142087e", "200142107e"),
            ("wrong wide opcode", f"41{tag:02x}210e", f"41{tag - 1:02x}210e"),
        ], goal="program")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    functions = json.loads(path.read_bytes())["functions"]
    roots = {f["function"]: f["root"] for f in functions}
    for name in sorted(NAMES):
        check(member(path.parent, roots[name]).parent)
