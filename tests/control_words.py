"""Check scaled word offsets at both address widths in the real compiler."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted.modulecheck import member
from changes import checked_rows, reject_ir, reject_wasm


OPCODES = {"wc_load": 0x29, "wc_store": 0x37}


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    assert {"translation", "preservation", "total", "satisfiable", "execution",
            "compiled", "certified"} <= record["checks"].keys()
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
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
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
    for name in OPCODES:
        check(member(path.parent, roots[name]).parent)
