"""Prove a query in a condition that updates one record before a branch writes another."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel

ROOT = Path(__file__).resolve().parents[1]
WASM = [
    ("store another mark", "4201210620041010", "4202210620041010"),
    ("mark the key", "41086a2104420121", "41006a2104420121"),
    ("compare another width", "200742015121", "200742005121"),
    ("lose the early return", "3703000c010b", "3703000c000b"),
    ("write the other field on a hit", "41086a2103420121062003", "41006a2103420121062003"),
    ("read the key after the mark", "41086a2903002106200310", "41006a2903002106200310"),
]

# Places for the updating condition that the proved example doesn't use,
# with the body fields that each source observes.
PLACES = {
    "nested": (1, "if id > 0 { if mark(p, id) { put(p, id, 2); } } b.live = 1;"),
    "read before": (1, "let k = link(p, id); if mark(p, k) { b.live = 1; }"),
    "read after": (2, "if mark(p, id) { b.live = 1; } b.serial = link(p, id);"),
}


def places(work):
    """The model and the captured source agree on a hit, a miss and a missing row."""
    text = (ROOT / "examples/condition_effects/enter.goose").read_text()
    before = text[:text.index("// The condition reads")]
    for label, (fields, body) in PLACES.items():
        path = work / "enter.goose"
        path.write_text(f"{before}fn enter(p: Program&, b: Body&, id: i64) {{ {body} }}\n")
        output = subprocess.check_output([ROOT / "gooxedo", "goals", path, "enter"], text=True)
        folder = Path(output.splitlines()[-1])
        laws = []
        for row in range(3):
            args = ", ".join(["[[1n, 0n], [0n, 1n]]", *[f"{5 + i}n" for i in range(fields)], f"{row}n"])
            laws.append(f"""def same{row}() ->
  {{Model.run({args}) == G.eval(C.tree(), C.inputs({args}), S.Exact{{}}) : S.Value}}:
  {{==}}

def ends{row}() -> {{finishes(Model.run({args})) == {"True" if row < 2 else "False"}{{}} : Bool}}:
  {{==}}
""")
        (folder / "Place.bend").write_text("""import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S

def finishes(v: S.Value) -> Bool:
  match v:
    case S.Good{_}: True{}
    case S.Fault{}: False{}

""" + "\n".join(laws))
        run = subprocess.run(["bend", "Place.bend", "--check-only"], cwd=folder, capture_output=True, text=True)
        assert run.returncode == 0 and "ALL PROOFS CHECK" in run.stdout, run.stdout + run.stderr
        print("Read an updating condition the same way twice:", label)


def sources(folder):
    ir, root, body = checked_rows(folder)
    assert body.stores == [0, 1] and body.revision is None and body.receiver is None
    nodes = ir["nodes"]
    program = nodes[nodes[root]["first"]]
    other = nodes[program["next"]]
    branch = nodes[nodes[nodes[root]["right"]]["first"]]
    query = nodes[branch["left"]]
    receiver = nodes[query["first"]]
    key = nodes[receiver["next"]]
    stored, = [n for n in nodes.values() if n["kind"] == 36 and n["id"] == branch["next"]]
    index = nodes[nodes[stored["right"]]["left"]]
    reject_ir(ir, root, [
        (branch, "left", key["id"]), (query, "type_id", 5), (query, "coerced_type", 1),
        (query, "symbol", key["symbol"]), (receiver, "symbol", other["symbol"]), (receiver, "next", -1),
        (nodes[key["first"]], "symbol", other["symbol"]), (index, "type_id", 5),
    ])
    # A loop next to a write is refused in the callee as well as the root.
    kernel.stored_fields(body.evidence)
    changed = copy.deepcopy(body.evidence)
    rows = {n["id"]: n for n in changed["nodes"]}
    setter = next(f["root"] for f in changed["functions"] if f["function"] == "put")
    rows[rows[setter]["right"]]["kind"] = 28
    try:
        kernel.stored_fields(changed)
    except ValueError as exc:
        assert "unsupported loop" in str(exc), exc
    else:
        raise AssertionError("accepted a loop in a query that writes")


def verify():
    source = ROOT / "examples/condition_effects"
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", source / "enter.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)
    row, = [r for r in json.loads(module.read_bytes())["functions"] if r["function"] == "enter"]
    check(module.parent / f"function-{row['root']}")
    with tempfile.TemporaryDirectory() as work:
        places(Path(work))


def check(folder):
    sources(folder)
    subprocess.run(["node", ROOT / "tests/condition_effects.mjs", folder], check=True)
    reject_wasm(folder, json.loads((folder / "receipt.json").read_bytes()), WASM)


if __name__ == "__main__":
    verify()
