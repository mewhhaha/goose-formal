"""Read-only slices beside a record reference."""
import copy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from unittest.mock import patch

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from row_slices import refuse
from trusted import capture, kernel


ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path(__file__).with_suffix(".goose")
NAMES = {"life_isl_enc_cls_ord"}
CHANGES = {
    "enter": [("read another frame field", "41d6026a", "41d7026a"),
              ("accept the first class after the last", "7c590d00", "7c550d00"),
              ("subtract the other way", "200220057d", "200520027d"),
              ("start at the second root", "42002105200342", "42012105200342")],
    "stop": [("admit one row too many", "20052007590d01", "20052007550d01"), ("wrong stride", "4103746a", "4102746a"),
             ("take another root", "2002520d00", "2002510d00"), ("forget the cursor", "420320067e20087c", "420320067e20067c")],
    "step": [("skip a row", "200542017c", "200542027c")],
}

# Terms that leave every record, buffer and table alone. Let also stands
# for a store through an i64 reference, which is refused by its parameter.
READS = set("""
    Abort Name Member Boolean Constant NamedPower NamedLimit NamedMagnitude Literal32 WidenUnsigned Magnitude
    Integer Boundary Power Length Index Column OpenTable Earlier RowsWithin ChildLists Bitmap ValidViews
    Reaches Ends Tours VisitsTwo ValidRuns RankedLayout RankedRegion RankedClone RankedStorage RankedTail RankedFrame RankedPrefix RankedImage
    SearchVia Search LinkedRows GuardedRows Chain Follow Walk Span Across Endpoint Limit Slice While
    EmptyBytes AsSlice EmptyView Literal EmptyRow MaskWord RowCell Linked Unsigned Narrow CheckedNarrow Shr SignedShr
    Loop RankedTree DepthTree Deep Rounds Expanded Ranked Limited LimitedRows Recur ShortFold Fold ScratchByte
    CursorPrefix ZeroBytes Part CursorSuffix SignedText Each Step Pair First Second From32 Ctz64 From64 To32 To64
    Demote Promote Ordered WrapI8 WrapI16 Widen16 Cast32 Widen32 CheckedSigned Reinterpret Call CastU64
    WrapU64 Not Compute32 Compute Binary If Let Return Block Share
    Below ShortCells Trail Widen8 CastInt FloatBytes NoRows EmptyFields Fields SingleCells Negatives Known
""".split())


def source(folder):
    ir, root, _ = checked_rows(folder)
    nodes, types = ir["nodes"], ir["types"]
    params = []
    at = nodes[root]["first"]
    while at >= 0 and nodes[at]["kind"] == nodes[nodes[root]["first"]]["kind"]:
        params.append(nodes[at])
        at = nodes[at]["next"]
    record, _, _, typed = params
    view = types[typed["type_id"]]
    assert view["element"] == 5
    load, = (n for n in nodes.values() if n["kind"] == 22 and n["left"] >= 0
             and nodes[n["left"]]["symbol"] == typed["symbol"])
    reject_ir(ir, root, [
        (view, "flags", 0), (view, "array_kind", 6), (view, "storage", 1), (view, "element", 4), (view, "count", 3),
        (load, "type_id", 4), (load, "integer", 1), (nodes[load["left"]], "symbol", record["symbol"]),
        (nodes[load["right"]], "type_id", 6), (typed, "type_id", record["type_id"]),
    ])


def evidence(folder, receipt):
    """Change the capture and its signature together, so only the archived declarations can differ."""
    _, _, captured = checked_rows(folder)
    proof = (folder / "Proof.bendtt").read_text()
    signature, original = receipt["signature"], captured.evidence

    def audit(change=lambda fn: None):
        cap = copy.deepcopy(original)
        fn = cap["functions"][0]
        change(fn)
        sig = {**signature, "integer_slices": fn.get("integer_slices")}
        kernel.audit_inputs(proof, sig, cap, receipt["function"], receipt["wasm"])

    audit()
    (kind, element), = original["functions"][0]["integer_slices"]
    changes = [
        ("a narrow element", lambda fn: fn.update(integer_slices=[[kind, 4]])),
        ("an unsigned element", lambda fn: fn.update(integer_slices=[[kind, 9]])),
        ("another type", lambda fn: fn.update(integer_slices=[[element, 5]])),
        ("no slice", lambda fn: fn.pop("integer_slices")),
        ("the slice before the record", lambda fn: fn.update(params=[fn["params"][i] for i in (3, 1, 2, 0)])),
    ]
    for label, change in changes:
        try:
            audit(change)
        except (ValueError, KeyError):
            continue
        raise AssertionError(f"accepted {label}")

    # The archived text of the captured body has to be free of writes too.
    body, fn = (folder / "Capture.bend").read_text(), original["functions"][0]
    assert capture.slices_unchanged(fn, body)
    assert not capture.slices_unchanged({**fn, "word_cell": [1, 7]}, body)
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        (case / "Capture.bend").write_text(body + "G.Update{")
        # The comparison of this text with the proof would stop it earlier.
        with patch.object(kernel, "audit_tree"):
            refuse("a write", lambda: kernel.audit(case, receipt["wasm"], signature, receipt["function"], None),
                   "beside a write")

    def callee(slices):
        cap = copy.deepcopy(original)
        cap["functions"].append({**copy.deepcopy(fn), "index": 1, "integer_slices": slices})
        kernel.audit_inputs(proof, signature, cap, receipt["function"], receipt["wasm"])

    callee([[kind, element]])
    refuse("a narrow element in a callee", lambda: callee([[kind, 4]]), "integer slice layout")
    refuse("a missing slice in a callee", lambda: callee([[kind + 1, element]]), "integer slice in a callee")
    refuse("another slice in a callee", lambda: callee([[element, element]]), "integer slice layout")
    assert capture.walk_parameter(fn) == 3
    for wrong in (0, 1, 4):
        refuse(f"a walk over parameter {wrong}", lambda: capture.walk_parameter({**fn, "span": wrong}), "slice traversal")
    print("Rejected", len(changes) + 2, "slice layouts and three walks beside a record")


def layouts():
    """Evaluate the source and the model of functions that mix slices and records."""
    maximum = "Z.mask(64n)"
    none = "S.literal32([125n,127n,127n,127n,15n])"  # 2^32 - 3, the pattern of an i32
    goals = {
        "flagged": [("3n,4n,[],0n", "4n"), ("3n,4n,[[0n],[1n]],0n", "7n"), ("3n,4n,[[0n],[1n]],1n", "3n"),
                    # Any other byte than zero counts as true.
                    ("3n,4n,[[0n],[2n]],1n", "3n"), (f"3n,4n,[[0n]],{maximum}", "4n")],
        "narrow": [("[[8n],[9n]],1n", "9n"), ("[[8n],[9n]],2n", None)],
        "unsigned": [("[[5n]],[[6n],[7n]],0n", "11n"), ("[[5n]],[[6n],[7n]],1n", "0n")],
        "swapped": [("4n,[[0n],[2n]],[[8n],[9n]],0n", "8n"), ("4n,[[0n],[2n]],[[8n],[9n]],1n", "2n"),
                    ("4n,[[0n],[2n]],[[8n]],1n", "4n")],
        "records": [("4n,[[1n,21n]],[[1n,31n]],0n", "31n"), ("4n,[[1n,21n]],[[0n,31n]],0n", "4n"), ("4n,[[1n,21n]],[],0n", "21n")],
    }
    for name, cases in goals.items():
        folder = Path(subprocess.check_output([ROOT / "gooxedo", "goals", SOURCE, name], text=True).splitlines()[-1])
        check_examples(folder, [(args, True, f"S.word({n})" if n else none) for args, n in cases], model=True, evaluate=True)
    print("Evaluated", sum(map(len, goals.values())), "calls with slices beside a record")


def terms():
    """Each term of the source language either writes or is listed above."""
    text = (ROOT / "src/Goose.bend").read_text()
    text = text[text.index("\ntype Expr") + 1:]
    known = set(re.findall(r"^  ([A-Z]\w*)\{", text[:re.search(r"\n(def|law|type) ", text).start()], re.M))
    writes = set(re.search(r"\((.*)\)", capture.WRITES.pattern).group(1).split("|"))
    assert writes.isdisjoint(READS) and writes | READS == known, known ^ (writes | READS)
    return len(known)


def writers():
    """A write to the record could change what a slice of its table shows."""
    dump = subprocess.check_output([os.environ.get("GOOSEW", "goosew"), "--library", "-O2", "--check", "--dump-ir", SOURCE])
    ir = json.loads(dump)
    roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    names = ("stored", "stored_after", "updated", "relayed", "text_stored", "lent", "lent_after")
    for name in names:
        refuse(name, lambda: capture.capture_root(ir, roots[name]), "beside a write")
    refuse("delegated", lambda: capture.capture_root(ir, roots["delegated"]), "IR capture: ")
    for name in (*names, "delegated"):
        run = subprocess.run([ROOT / "gooxedo", "goals", SOURCE, name], capture_output=True, text=True)
        assert run.returncode == 1 and "Traceback" not in run.stderr, run.stderr
    print("Rejected", len(names) + 1, "writers beside a slice")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    source(folder)
    evidence(folder, receipt)
    layouts()
    terms()
    writers()
    for goal, cases in CHANGES.items():
        reject_wasm(folder, receipt, cases, goal=goal)


if __name__ == "__main__":
    import sys
    check(Path(sys.argv[1]))
