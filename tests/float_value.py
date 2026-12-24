"""Check the f32 round trip of float literals in the optimizer."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import float_casts
from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture


def source_checks(folder):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    first = nodes[nodes[root]["right"]]["first"]
    branch, final = nodes[first], nodes[nodes[first]["next"]]
    test = nodes[branch["left"]]
    call, kind = nodes[test["left"]], nodes[test["right"]]
    returned = nodes[nodes[branch["right"]]["first"]]
    widen = nodes[returned["first"]]
    narrow = nodes[widen["left"]]
    value = nodes[narrow["left"]]
    reject_ir(ir, root, [
        (widen, "flags", widen["flags"] | 512),
        (narrow, "type_id", 11), (widen, "type_id", 10), (value, "type_id", 10),
        (narrow, "symbol", 0), (call, "symbol", -1), (kind, "symbol", kind["symbol"] + 1),
    ])
    # `as f32` rounds a value like `as! f32` does.
    prior, narrow["flags"] = narrow["flags"], narrow["flags"] & ~512
    assert capture.capture_root(ir, root) == original
    narrow["flags"] = prior
    # The other path gets casts of its own, since a tree cannot share a node.
    def copied(i):
        if i == -1:
            return -1
        new = max(nodes) + 1
        nodes[new] = {**nodes[i], "id": new}
        for key in ("left", "right", "third", "first", "next"):
            nodes[new][key] = copied(nodes[i][key])
        return new

    # These programs are valid but different. The capture must show it.
    for label, node, key, changed in [
        ("drop both casts", returned, "first", value["id"]),
        ("convert on the other path", final, "first", copied(widen["id"])),
    ]:
        prior, node[key] = node[key], changed
        assert capture.capture_root(ir, root) != original, label
        node[key] = prior


def examples(folder):
    # The checked terms nest one level for each converted bit.
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20000))

    def bits(x):
        return f"S.Good{{S.Float{{64n, {x}n}}}}"

    # Unary results stay small only for tiny magnitudes. All of these are
    # below half of the least binary32 value and round to a signed zero.
    rows = "[" + ",".join(["[0n,0n,19n]"]*12 + ["[4n,0n,32n]", "[4n,0n,64n]"]) + "]"
    check_examples(folder, [
        ("[],10n,1n", True, bits(0)), ("[],11n,1n", True, bits(1)), ("[],5n,3n", True, bits(3)),
        (f"{rows},12n,2n", True, bits(0)), (f"{rows},13n,2n", True, bits(2)),
        (f"{rows},14n,2n", False, "S.Fault{}"),
    ])
    nan_contract(folder)


def nan_contract(folder):
    """A NaN is admitted only for a built-in type other than f32."""
    rows = "[" + ",".join(["[0n,0n,19n]"]*12 + ["[4n,0n,32n]", "[4n,0n,64n]"]) + "]"
    terms = ["import Base", "import ./Semantics.bend as S", "import ./Goose.bend as G",
             "import ./Capture.bend as C", "import ./Requires.bend as R"]
    cases = (5, True), (10, False), (11, True), (12, False), (13, False)
    for ty, allowed in cases:
        terms.append(f"""
def nan{ty}(+x: Nat,nan: {{S.ordered64(x) == False{{}} : Bool}}) ->
  {{G.eval(R.entry(),C.inputs({rows},{ty}n,x),S.Exact{{}}) == S.bit({allowed}{{}}) : S.Value}}:
  %Equal.sym(Bool,S.ordered64(x),False{{}},nan) :
    {{S.choose(S.bit(_),S.bit(True{{}}),S.bit({allowed}{{}})) == S.bit({allowed}{{}}) : S.Value}}
  {{==}}""")
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        (case / "Nan.bend").write_text("\n".join(terms) + "\n")
        run = subprocess.run(["bend", "Nan.bend", "--check-only"], cwd=case, capture_output=True, text=True)
    assert run.returncode == 0 and "ALL PROOFS CHECK" in run.stdout, (run.stdout + run.stderr)[:2000]
    print("Checked a NaN against", len(cases), "types")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    float_casts.check()
    source_checks(folder)
    examples(folder)
    reject_wasm(folder, record, [
        ("select f64", "420a520d00", "420b520d00"),
        ("invert the type test", "420a520d00", "420a510d00"),
        ("drop both casts", "2002b6bb2103", "200221032002"),
        ("lose the original value", "200221030c00", "200321030c00"),
    ], goal="enter", isolated=True)
