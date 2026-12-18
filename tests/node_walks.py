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

def cycle() -> {ok([[0n,0n,18n,0n,0n,0n,0n,1n],[0n,0n,21n]],0n) == S.bit(False{}) : S.Value}: {==}
def dangling() -> {ok([[0n,0n,21n,0n,0n,0n,0n,1n]],0n) == S.bit(False{}) : S.Value}: {==}
def unused() -> {ok([[0n,0n,17n,0n,0n,0n,0n,9n]],0n) == S.bit(True{}) : S.Value}: {==}
def name() -> {ok([[0n,0n,17n]],0n) == S.bit(True{}) : S.Value}: {==}
""")
        subprocess.run(["bend", "PathsTest.bend", "--verdict"], check=True, cwd=case)


def child(folder, record):
    assert "transition" in record["claims"]
    ir, root, source = checked_rows(folder)
    nodes = ir["nodes"]
    chain = lambda block: list(capture.chain(capture.ReadTable(nodes), nodes[block]["first"]))
    skip, borrow, tail, branch, last, nxt, loop, finish = chain(nodes[root]["right"])
    step, reload = chain(loop["right"])
    index = nodes[nodes[borrow["right"]]["left"]]
    link, = chain(branch["third"])
    reject_ir(ir, root, [
        (skip, "third", branch["third"]), (index, "right", last["right"]),
        (ir["types"][borrow["type_id"]], "flags", 4), (borrow, "flags", borrow["flags"] | 1),
        (branch, "third", branch["right"]), (last, "right", index["right"]),
        (loop, "third", branch["right"]), (step, "right", last["right"]),
        (reload, "right", tail["right"]), (reload, "next", finish["id"]),
        (finish, "right", link["right"]), (nodes[link["right"]], "flags", nodes[link["right"]]["flags"] | 512),
    ])
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        (case / "ChainTest.bend").write_text("""import Base
import ./Capture.bend as T
import ./Goose.bend as G
import ./Requires.bend as R
import ./Semantics.bend as S

def allowed(xs: List<&2,List<&2,Nat>>, a: Nat, b: Nat) -> S.Value:
  G.eval(R.entry(),T.inputs(xs,a,b),S.Exact{})

# The old tail becomes a self-loop only after the link store.
def self() -> {allowed([[0n,0n,0n,0n,0n,1n],[]],0n,1n) == S.bit(False{}) : S.Value}: {==}
def cycle() -> {allowed([[0n,0n,0n,0n,0n,1n],[],[0n,0n,0n,0n,0n,0n,1n]],0n,2n) == S.bit(False{}) : S.Value}: {==}
def missing() -> {allowed([],1n,0n) == S.Fault{} : S.Value}: {==}
def tail() -> {allowed([[0n,0n,0n,0n,0n,1n]],0n,0n) == S.Fault{} : S.Value}: {==}
def dangling() -> {allowed([[0n,0n,0n,0n,0n,1n],[],[0n,0n,0n,0n,0n,0n,3n]],0n,2n) == S.bit(False{}) : S.Value}: {==}
""")
        subprocess.run(["bend", "ChainTest.bend", "--verdict"], check=True, cwd=case)
    subprocess.run(["node", ROOT / "tests/list_links.mjs", folder], check=True)
    reject_wasm(folder, record, [
        ("skip the zero child", "20024200590d00", "20024200550d00"),
        ("read the parent first", "411c6a410410fd174104", "41186a410410fd174104"),
        ("link the wrong column", "41206a410410fd172104", "411c6a410410fd172104"),
        ("overwrite unrelated node field", "41186a410410fd172105", "41146a410410fd172105"),
    ], goal="enter")
    reject_wasm(folder, record, [
        ("stop at successor zero", "20044100480d01", "200441004c0d01"),
        ("save the first child as the last", "2007a721042003", "2002a721042003"),
    ], goal="stop")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert {"translation", "preservation", "total", "satisfiable", "execution",
            "compiled", "certified"} <= record["checks"].keys()
    if record["function"] == "append_child":
        return child(folder, record)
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
    # Both signed guards resume with the same locals. The final
    # iteration distinguishes zero from a negative sentinel.
    reject_wasm(folder, record, [
        ("skip the zero node", "20034200530d01", "20034200570d01"),
    ], goal="stop")
    if record["function"] == "check_reference_kind":
        # Exhaustion discards the next cursor. Check its address on a
        # taken back edge with enough fuel to visit the successor.
        reject_wasm(folder, record, [
            ("read next instead of left", "41246a4104", "41206a4104"),
        ], goal="step")
        return reject_wasm(folder, record, [
            ("wrong index tag", "4216510d00", "4217510d00"),
            ("skip cast", "422d520d01", "422c520d01"),
            ("wrong reference class", "420121020c03", "420021020c03"),
        ], goal="stop")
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
        matches = [f for f in record["functions"] if f["function"] in
                   ("check_place_root", "check_reference_kind", "append_child")]
        assert matches
        for fn in matches:
            check(member(path.parent, fn["root"]).parent)
    else:
        check(path.parent)
