"""Check projections, executable results and termination of compiler node walks."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture
from trusted.modulecheck import member


def paths(folder):
    # Exercise the actual entry condition against cycles, reachable and
    # unreachable bad indices, and a terminal name.
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        (case / "PathsTest.bend").write_text("""import Base
import ./Capture.bend as T
import ./Goose.bend as G
import ./Requires.bend as R
import ./Semantics.bend as S

def ok(xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  G.eval(R.entry(),T.inputs(xs,i),S.Exact{})

def cycle() -> {ok([[0n,0n,18n,0n,0n,0n,0n,1n],[0n,0n,23n]],0n) == S.bit(False{}) : S.Value}: {==}
def dangling() -> {ok([[0n,0n,21n,0n,0n,0n,0n,1n]],0n) == S.bit(False{}) : S.Value}: {==}
def unused() -> {ok([[0n,0n,17n,0n,0n,0n,0n,9n]],0n) == S.bit(True{}) : S.Value}: {==}
def name() -> {ok([[0n,0n,17n]],0n) == S.bit(True{}) : S.Value}: {==}
""")
        subprocess.run(["bend", "PathsTest.bend", "--verdict"], check=True, cwd=case)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "preservation", "total", "satisfiable", "execution",
            "compiled", "certified"} <= record["checks"].keys()
    assert {"resolves", "necessary", "cutoff"} <= set(record["claims"])
    ir, root, source = checked_rows(folder)
    nodes = ir["nodes"]
    chain = lambda block: list(capture.chain(capture.ReadTable(nodes), nodes[block]["first"]))
    cursor, loop, finish = chain(nodes[root]["right"])
    row, guard, branch = chain(loop["right"])
    change, = chain(branch["right"])
    index = nodes[nodes[row["right"]]["left"]]
    reject_ir(ir, root, [
        (index, "right", cursor["right"]), (row, "flags", row["flags"] | 1),
        (ir["types"][row["type_id"]], "flags", 0), (guard, "third", branch["third"]),
        (change, "next", finish["id"]), (branch, "third", -1),
        (change, "right", cursor["right"]), (change, "integer", 28),
    ])
    paths(folder)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    reject_wasm(folder, record, [
        ("skip the zero node", "20034200530d01", "20034200570d01"),
    ], goal="enter")
    reject_wasm(folder, record, [
        ("wrong name test", "4211520d00", "4212520d00"),
        ("read left instead of symbol", "41346a4104", "41246a4104"),
        ("follow a different kind", "4216510d00", "4214510d00"),
        ("wrong non-place sentinel", "427e21020c03", "427f21020c03"),
    ], goal="stop")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    record = json.loads(path.read_bytes())
    if "functions" in record:
        fn, = [f for f in record["functions"] if f["function"] == "check_place_root"]
        path = member(path.parent, fn["root"])
    check(path.parent)
