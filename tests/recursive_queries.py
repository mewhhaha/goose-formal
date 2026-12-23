"""Read-only queries that call themselves, with proofs that the tool generates."""
import json
from pathlib import Path
import subprocess
import tempfile

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm

ROOT = Path(__file__).resolve().parents[1]

NONE = "Z.weight(31n)"


def node(kind, left=None, right=None, integer=0):
    """A row with the columns that both queries read."""
    link = lambda i: NONE if i is None else f"{i}n"
    return f"[{integer}n,0n,{kind}n,0n,0n,0n,0n,{link(left)},{link(right)}]"


def rows(*items):
    return "[" + ",".join(items) + "]"


NAME, UNARY, MEMBER, INDEX = 17, 18, 21, 22
PATHS = rows(node(NAME), node(MEMBER, 0), node(UNARY, 1, integer=23), node(UNARY, 1), node(MEMBER), node(MEMBER, 9), node(9))
CYCLE = rows(node(MEMBER, 1), node(MEMBER, 0))
CASES = {
    "cc_loop_path": [
        *((f"{PATHS},{i}n", True, answer) for i, answer in enumerate((True, True, True, False, False))),
        (f"{PATHS},5n", False, "S.Fault{}"), (f"{PATHS},6n", True, False), (f"{PATHS},7n", False, "S.Fault{}"),
        (f"{CYCLE},0n", False, "S.Fault{}"),
        # The link of a plain unary operator is not followed.
        (rows(node(UNARY, 0)) + ",0n", True, False),
    ],
    "cg_replayable": [
        *((f"{PATHS},{i}n", True, answer) for i, answer in enumerate((True, True, True, True, True))),
        (f"{PATHS},5n", False, "S.Fault{}"), (f"{PATHS},6n", True, False), (f"{CYCLE},1n", False, "S.Fault{}"),
        (rows(node(NAME), node(9), node(INDEX, 0, 0), node(INDEX, 0, 1)) + ",2n", True, True),
        (rows(node(NAME), node(9), node(INDEX, 0, 0), node(INDEX, 0, 1)) + ",3n", True, False),
        # The condition asks for both links, although the first one decides.
        (rows(node(9), node(INDEX, 0, 5)) + ",1n", False, False),
    ],
}
CHANGES = {
    "cc_loop_path": [
        ("followed column", "1741246a", "1741286a"), ("operator", "4217520d01", "4218520d01"),
        ("answer at a name", "410121020c010b0240", "410021020c010b0240"),
    ],
    "cg_replayable": [
        ("second child", "1741286a", "1741246a"), ("integer kind", "420c520d01", "420d520d01"),
        ("answer below zero", "0d00410121020c010b2000", "0d00410021020c010b2000"),
    ],
}


def capture_checks(folder):
    """The nested calls keep the receiver, and the guard keeps its test."""
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    fn = nodes[root]
    guard = nodes[nodes[nodes[fn["right"]]["first"]]["left"]]
    calls = [n for n in nodes.values() if n["kind"] == 20 and n["symbol"] == fn["symbol"]
             and nodes[n["first"]]["symbol"] == nodes[fn["first"]]["symbol"]]
    receiver, link = nodes[calls[0]["first"]], nodes[nodes[calls[0]["first"]]["next"]]
    reject_ir(ir, root, [(guard, "integer", 40), (receiver, "symbol", nodes[guard["left"]]["symbol"]), (link, "type_id", 1)])


def missing_route(record):
    """A condition that leaves out a link the query follows gets no proof."""
    conditions = json.loads((ROOT / "examples/codegen/recursive/replayable.json").read_text())
    conditions[0]["requires"][3].pop()
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "conditions.json"
        path.write_text(json.dumps(conditions))
        result = subprocess.run([ROOT / "gooxedo", "verify", record["source"], record["function"], "--module", record["module"],
                                 "--auto", "--wasm", "-O2", "--contracts", path], capture_output=True, text=True)
    assert result.returncode and "Safety.total: found no proof that the condition excludes a fault" in result.stderr, result.stderr
    print("Refused a condition without one of the links")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    capture_checks(folder)
    if name == "cg_replayable":
        missing_route(record)
    check_examples(folder, CASES[name])
    reject_wasm(folder, record, CHANGES[name], goal="inner_level")
