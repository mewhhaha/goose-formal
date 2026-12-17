"""Exercise detached-loop checks through real syntax, IR and interface projections."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import bitwise, frontend, shift


SOURCE = """fn masked(n: i32&?, x: i32) -> i32 {
    var y = x;
    if n != null {
        while y > 0 {
            y = (y & ~3) >> 1;
        }
    }
    return y;
}
"""


def project(ir):
    return frontend.check(json.dumps(ir).encode(), None,
                          projections={"bitwise": (bitwise, {}), "shifts": (shift, {})})["detached"]


def reject(ir, node, key, value, reason):
    before = node[key]
    node[key] = value
    try:
        project(ir)
    except ValueError as exc:
        assert reason in str(exc), exc
    else:
        raise AssertionError(f"accepted {reason}")
    finally:
        node[key] = before


def exercise(source):
    raw = subprocess.check_output([sys.argv[1], "--library", "-O2", "--check", "--dump-ir", source])
    ir = json.loads(raw)
    nodes = ir["nodes"]
    rows = project(ir)
    assert len(rows) == 3 and len({r["block"] for r in rows}) == 1
    complement, = [r for r in rows if r["mode"] == "folded"]
    reference, = [n for n in nodes if n["kind"] == 40]
    ty = ir["types"][reference["type_id"]]
    reject(ir, reference, "flags", 0, "wrong type constructor")
    reject(ir, ty, "flags", 0, "wrong type constructor")
    reject(ir, ty, "element", 5, "wrong type constructor")
    shift_row, = [r for r in rows if nodes[r["copy"]]["integer"] == 44]
    loop = nodes[shift_row["loop"]]
    copy = nodes[shift_row["copy"]]
    reject(ir, loop, "right", shift_row["block"], "shared or cyclic copy")
    reject(ir, loop, "third", copy["right"], "external reference into copy")
    reject(ir, copy, "scope", loop["scope"], "checked or declared")
    reject(ir, copy, "integer", 43, "wrong shift operator")
    reject(ir, copy, "integer", 38, "wrong unchecked operation")
    reject(ir, nodes[complement["checked"]], "integer", -3, "invalid folded complement")
    reject(ir, nodes[nodes[complement["copy"]]["left"]], "integer", 2, "invalid folded complement")


with tempfile.TemporaryDirectory() as folder:
    source = Path(folder) / "loop.goose"
    for spelling in ("i32&?", "i32?"):
        source.write_text(SOURCE.replace("i32&?", spelling))
        exercise(source)
print("Checked both optional references, detached operators and 20 corruptions.")
