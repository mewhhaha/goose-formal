"""Fields read through a reference that a record parameter stores."""
import copy
import json
import os
from pathlib import Path
import subprocess

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from row_slices import refuse
from trusted import capture, kernel


ROOT = Path(__file__).resolve().parents[1]
SOURCE = Path(__file__).with_suffix(".goose")
NAMES = {"life_isl_can_decode_root"}
CHANGES = [
    ("count through another pointer", "052008200041b82710fd1741b427", "052008200041b82710fd1741b027"),
    ("read through another pointer", "050c010b200041b82710fd1741b427", "050c010b200041b82710fd1741b827"),
    ("read another inner table", "0b200041b82710fd1741b4276a410410fd17410410fd1728020041e80610fd1741a001",
     "0b200041b82710fd1741b4276a410410fd17410410fd1728020041e80610fd1741b801"),
    ("wrong stride", "4102746a", "4103746a"), ("count another table of the parent", "41ec056a", "41ec066a"),
    ("count two groups", "420320027e", "420220027e"), ("subtract the classes", "7e20037c53", "7e20037d53"),
    ("start one class later", "2001ac42027d", "2001ac42017d"), ("skip a symbol", "427f2001ac7d", "427e2001ac7d"),
]


def source(folder):
    ir, root, _ = checked_rows(folder)
    nodes, types, tokens = ir["nodes"], ir["types"], ir["tokens"]
    reads = [n for n in nodes.values() if n["kind"] == 21 and nodes[n["left"]]["kind"] == 18
             and nodes[nodes[n["left"]]["left"]]["kind"] == 21]
    assert {tokens[n["token"]]["text"] for n in reads} == {"ord_to_glob"}
    read = reads[0]
    borrow = nodes[read["left"]]
    holder = nodes[borrow["left"]]
    base = nodes[holder["left"]]
    ref = types[holder["type_id"]]
    item, field, outer = types[ref["element"]], nodes[read["symbol"]], nodes[holder["symbol"]]
    decl = nodes[item["declaration"]]
    reject_ir(ir, root, [
        (ref, "storage", 1), (ref, "size", 8), (ref, "flags", 1), (ref, "kind", 6), (ref, "element", base["type_id"]),
        (item, "first", field["id"]), (item, "kind", 7), (decl, "first", field["id"]), (decl, "type_id", ref["id"]),
        (decl, "flags", 0), (field, "integer", field["integer"] + 4), (field, "type_id", 5), (outer, "type_id", 5),
        (borrow, "integer", 22), (borrow, "type_id", base["type_id"]), (borrow, "coerced_type", 5),
        (base, "integer", 22), (holder, "symbol", outer["next"]), (holder, "type_id", base["type_id"]),
        (read, "symbol", field["next"]), (read, "symbol", outer["id"]), (read, "type_id", 5),
    ])


def evidence(folder, receipt):
    """Change the capture and its signature together, so only the archived declarations can differ."""
    _, _, captured = checked_rows(folder)
    proof = (folder / "Proof.bendtt").read_text()
    signature, original = receipt["signature"], captured.evidence

    def audit(change=lambda cap: None):
        cap = copy.deepcopy(original)
        change(cap)
        record = cap["functions"][0]["projected"]
        kernel.audit_inputs(proof, {**signature, "projected": record}, cap, receipt["function"], receipt["wasm"])

    def change(**values):
        def apply(cap):
            inner, = (f for f in cap["functions"][0]["projected"]["observed"] if "through" in f)
            inner.update(values)
        return apply

    def without(key):
        def apply(cap):
            inner, = (f for f in cap["functions"][0]["projected"]["observed"] if "through" in f)
            del inner[key]
        return apply

    audit()
    inner, = (f for f in original["functions"][0]["projected"]["observed"] if "through" in f)
    ref = inner["reference"]
    cases = [
        ("another inner offset", change(offset=inner["offset"] + 24)),
        ("another pointer", change(reference={**ref, "offset": ref["offset"] + 4})),
        ("another reference type", change(reference={**ref, "id": ref["id"] + 1})),
        ("a table of the parent", without("reference")),
        ("a field of the parent", without("through")),
        ("another parent field", change(through=inner["through"] + 1)),
        ("another ordinal", change(ordinal=inner["ordinal"] + 1)),
        ("another name", change(name="ord_to_glob")),
        ("another stride", change(table={**inner["table"], "stride": 8})),
        ("no inner field", lambda cap: cap["functions"][0]["projected"].update(
            observed=[f for f in cap["functions"][0]["projected"]["observed"] if "through" not in f])),
        ("no result", lambda cap: cap["functions"][0].update(results=[])),
    ]
    nodes = {n["id"]: n for n in original["nodes"]}
    row_read = next(n for n in nodes.values() if n["kind"] == 22 and nodes[n["left"]]["kind"] in (18, 21))
    read = next(n for n in nodes.values() if n["kind"] == 21 and nodes[n["left"]]["kind"] == 18
                and nodes[nodes[n["left"]]["left"]]["kind"] == 21)
    parent = nodes[nodes[read["left"]]["left"]]["left"]

    def assign(target):
        blank = dict.fromkeys(target, -1)
        return lambda cap: cap["nodes"].append({**blank, "id": max(nodes) + 1, "kind": 36, "left": target["id"],
                                                "right": target["id"], "token": target["token"], "flags": 0})

    def retype(cap):
        next(n for n in cap["nodes"] if n["id"] == parent)["type_id"] = nodes[read["left"]]["type_id"]

    cases += [("a store to a row", assign(row_read)), ("a store to an inner field", assign(read)),
              ("a pointer in another record", retype)]
    for label, apply in cases:
        try:
            audit(apply)
        except (ValueError, KeyError):
            continue
        raise AssertionError(f"accepted {label}")

    body, fn = (folder / "Capture.bend").read_text(), original["functions"][0]
    assert capture.slices_unchanged(fn, body)
    assert not capture.slices_unchanged(fn, body + "G.Update{")
    print("Rejected", len(cases), "layouts behind a stored reference")


def layouts():
    """Evaluate the source and the model of small functions."""
    goals = {
        "key_at": [("4n,[[8n],[9n]],1n", "9n"), ("4n,[[8n],[9n]],2n", "4n"), ("4n,[],0n", "4n")],
        "item_at": [("[[0n,5n]],[[0n,6n]],0n", "6n"), ("[[0n,5n]],[[1n,6n]],0n", "5n"), ("[],[[1n,6n]],0n", "0n")],
        # The inner fields used, on and total.
        "total": [("8n,True{},7n", "7n"), ("8n,False{},7n", "8n")],
        "code": [("3n", "3n")],
    }
    for name, cases in goals.items():
        folder = Path(subprocess.check_output([ROOT / "gooxedo", "goals", SOURCE, name], text=True).splitlines()[-1])
        check_examples(folder, [(args, True, f"S.word({n})") for args, n in cases], model=True, evaluate=True)
    print("Evaluated", sum(map(len, goals.values())), "calls that follow a stored reference")


def proofs():
    """Small programs with a theorem of their own, checked together with the kernel's audit."""
    names = ("next_value", "beside", "parents")
    runs = [subprocess.Popen([ROOT / "gooxedo", "verify", SOURCE, name, "--auto", "--wasm", "-O2"],
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) for name in names]
    for name, run in zip(names, runs, strict=True):
        output, _ = run.communicate()
        assert run.returncode == 0 and f"ALL PROOFS CHECK  {name}" in output, output
    print("Proved", len(names), "functions with several records or a record of its parameter's type")


def writers():
    """The model assumes that the inner record is separate and unchanged."""
    dump = subprocess.check_output([os.environ.get("GOOSEW", "goosew"), "--library", "-O2", "--check", "--dump-ir", SOURCE])
    ir = json.loads(dump)
    roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    names = ("two", "deeper", "stored", "stored_inner", "stored_row", "copied", "relayed", "lent")
    for name in names:
        refuse(name, lambda: capture.capture_root(ir, roots[name]), "IR capture: ")
        run = subprocess.run([ROOT / "gooxedo", "goals", SOURCE, name], capture_output=True, text=True)
        assert run.returncode == 1 and "Traceback" not in run.stderr, run.stderr
    print("Rejected", len(names), "functions that write or follow two references")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    source(folder)
    evidence(folder, receipt)
    layouts()
    proofs()
    writers()
    reject_wasm(folder, receipt, CHANGES)


if __name__ == "__main__":
    import sys
    check(Path(sys.argv[1]))
