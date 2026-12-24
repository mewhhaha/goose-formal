"""Check Boolean queries that publish their findings in one exclusive record."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from changes import checked_rows, reject_ir, reject_wasm
from receiver_queries import compare
import row_push
from tools import extractor
from trusted import capture, kernel

ROOT = Path(__file__).resolve().parents[1]
CHANGES = {
    "publish_key": [
        ("test the field instead of the new symbol", "20012903002000290300530d00", "20012903092000290300530d00"),
        ("report a negative id as found", "370300410021040c010b2001", "370300410121040c010b2001"),
        ("publish ref over the symbol", "20053a0008", "20053a0000"),
        ("invert the final answer", "29030920025121040c00", "29030920025221040c00"),
    ],
    "relay_key": [
        ("lose the store before the call", "42002108200520083703", "42012108200520083703"),
        ("drop the callee's answer", "200421030c000b2003", "410121030c000b2003"),
    ],
}
UNSUPPORTED = """struct Key { symbol: i64, field: i64 }
fn find(k: Key&, id: i64) -> bool { k.symbol = id; return id >= 0; }
fn both(a: Key&, b: Key&, id: i64) -> bool { a.symbol = id; b.symbol = id; return true; }
fn copy(a: Key&, b: Key&) -> bool { b.symbol = a.symbol; return true; }
fn alias(a: Key&) -> bool { a.field = 0; return copy(a, a); }
fn ignored(k: Key&, id: i64) -> i64 { if find(k, id) { return k.symbol; } return 0; }
fn other(a: Key&, b: Key&, id: i64) -> bool { a.field = 0; return find(b, id); }
"""
# Each guard repeats the statements after it, so the text doubles 25 times.
UNSUPPORTED += "fn many(k: Key&, id: i64) -> bool {" + " if id == 0 { k.symbol = id; }" * 25 + " return id >= 0; }\n"
# One early return repeats nothing, however long the statements after it are.
UNSUPPORTED += "fn long(k: Key&, id: i64) -> bool { if id < 0 { return false; }" + " k.symbol = id;" * 500 + " return true; }\n"


def changed_receipts(folder, receipt):
    """The signature, evidence and theorem must select the same record."""
    signature = receipt["signature"]
    assert {"linear_store", "linear_load", "current_load"} <= set(receipt["checks"])
    others = [i for i in range(-1, len(signature["projected"]["others"]) + 2) if i != signature["receiver"]]
    for wrong in (*others, None, True):
        changed = {**signature, "receiver": wrong}
        if wrong is None:
            del changed["receiver"]
        try:
            kernel.audit(folder, receipt["wasm"], changed, receipt["function"], receipt.get("contracts"))
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted {wrong} as the published record")
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(folder, Path(work) / "proof"))
        path = case / "capture.json"
        evidence = json.loads(path.read_bytes())
        function = evidence["functions"][0]
        # Change both files, so the check cannot stop at their difference.
        for wrong in (*others, None, True):
            function["receiver"] = wrong
            changed = {**signature, "receiver": wrong}
            if wrong is None:
                del function["receiver"], changed["receiver"]
            path.write_text(json.dumps(evidence))
            try:
                kernel.audit(case, receipt["wasm"], changed, receipt["function"], receipt.get("contracts"))
            except ValueError:
                pass
            else:
                raise AssertionError(f"accepted {wrong} in both the evidence and the signature")
    print(receipt["function"], "rejected", 2 * (len(others) + 2), "changed record selections")


def source_changes(folder):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    changes = []
    for n in nodes.values():
        # An assignment to a local loop cursor is not a publication.
        if n["kind"] == 36 and nodes[n["left"]]["kind"] == 21:
            field = nodes[n["left"]]
            changes.extend([(n, "integer", 26), (field, "symbol", -1), (field, "type_id", 6),
                            (nodes[field["left"]], "integer", 22)])
        elif n["kind"] == 33:
            value = nodes[n["first"]]
            changes.extend([(n, "symbol", -1), (value, "type_id", 5 if value["type_id"] == 1 else 1)])
    reject_ir(ir, root, changes)
    return body


def stale_reads(folder):
    """Change only the model. The translation law must notice each old receiver."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(shutil.copytree(folder, Path(work) / "proof"))
        compare(path)
        model = path / "Model.bend"
        original = model.read_text()
        for label, old, new in [
            ("stale symbol in the guard", "S.member(v4, 0n), S.member(v0", "S.member(v1, 0n), S.member(v0"),
            ("stale field in the answer", "S.member(v6, 2n)", "S.member(v4, 2n)"),
            ("lost update", "S.apply(~S.pair, S.bit(False{}), v4),", "S.apply(~S.pair, S.bit(False{}), v1),"),
        ]:
            assert original.count(old) == 1, label
            model.write_text(original.replace(old, new))
            run = subprocess.run(["bend", "Compare.bend", "--verdict"], cwd=path, capture_output=True, text=True)
            assert run.returncode and "SOME PROOFS FAIL" in run.stdout + run.stderr, (label, run)
    print("Bend rejected two stale reads and a lost update")


def steps(work, ir, name, root, reason):
    """Both readers agree on a publication that only the rule for one statement at a time can read."""
    assert capture.capture_root(ir, root).reading == "="
    work.mkdir()
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copy(path, work)
    data = json.dumps(ir).encode()
    extract = [*map(str, extractor.command(len(data))), name]
    known = subprocess.run([*extract, str(root)], input=data, capture_output=True)
    assert known.returncode and reason in known.stderr.decode(), (name, known)
    model = subprocess.check_output([*extract, f"={root}"], input=data)
    row_push.translation(work, ir, root, model)


def unsupported(work, compiler):
    source = work / "answers.goose"
    source.write_text(UNSUPPORTED)
    ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))
    for name, why, reason in [
        ("both", "expected one writable record", "expected one writable record in a Boolean query"),
        ("alias", "update aliases another argument", "publication must reborrow only the returned record"),
        ("ignored", None, "record publication outside a tail call"),
        ("other", "update must reborrow the same receiver", "publication must reborrow only the returned record"),
        ("many", None, "too many paths in a Boolean query"),
    ]:
        root, = [n for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == name]
        if why is None:
            steps(work / name, ir, name, root["id"], reason)
            continue
        try:
            capture.capture_root(ir, root["id"])
        except ValueError as exc:
            assert why in str(exc), (name, exc)
        else:
            raise AssertionError(f"accepted {name}")
        # The extractor enforces the same rules without the capture.
        run = subprocess.run([ROOT / "gooxedo", "model", source, name, "--library"], capture_output=True, text=True)
        assert run.returncode and reason in run.stderr, (name, run)
    root, = [n for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == "long"]
    assert len(capture.capture_root(ir, root["id"]).modules()["Capture.bend"]) > 16384
    model = subprocess.check_output([ROOT / "gooxedo", "model", source, "long", "--library"], text=True)
    assert len(model) > 16384
    print("Both projections rejected three unsupported publications and read two more one statement at a time")


def weakened(folder):
    """Every symbol type must have a row, in addition to the node chain."""
    condition = "G.RowsWithin{0n, 11n, 1n, False{}, 0n, 5n}"
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(folder, Path(work) / "proof"))
        (case / "Rows.bend").write_text("""import Base
import ./Semantics.bend as S

def answers(xs: List<&2,List<&2,Nat>>, +small: Bool) -> S.Value:
  S.rows_within(S.table(xs),0n,small,S.table([[0n],[0n]]))

law boundary:
  {[answers([],False{}),answers([[0n],[1n]],False{}),answers([[1n],[0n]],True{}),answers([[0n],[2n]],False{}),
    answers([[2n],[0n]],True{})] ==
   [S.bit(True{}),S.bit(True{}),S.bit(True{}),S.bit(False{}),S.bit(False{})] : List<&2,S.Value>}

def boundary():
  {==}
""")
        subprocess.run(["bend", "Rows.bend", "--verdict"], cwd=case, check=True)
        path = case / "Requires.bend"
        original = path.read_text()
        assert original.count(condition) == 1
        path.write_text(original.replace(condition, "G.Boolean{True{}}"))
        run = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case, capture_output=True, text=True)
        assert run.returncode and "Safety.total" in run.stdout + run.stderr, run
    print("Bend rejected a contract that admits a symbol without a type row")


def index_key(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    body = source_changes(folder)
    assert body.receiver == 2 and [f["name"] for f in body.records[2]["observed"]] == ["key_sym", "key_field", "key_ref"]
    changed_receipts(folder, receipt)
    weakened(folder)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    reject_wasm(folder, receipt, [
        ("publish the member as the base", "2005ac210a2007", "2006ac210a2007"),
    ], "published")
    reject_wasm(folder, receipt, [
        ("publish the kind of a name", "2006ac210a2007", "2005ac210a2007"),
        ("report a missing key as found", "370300410021040c010b2000", "370300410121040c010b2000"),
        ("store the field over the symbol", "4187026a410810fd172107", "41ff016a410810fd172107"),
        ("publish into the program", "200241900210fd1741ff016a410810fd172105427f210a",
         "200041900210fd1741ff016a410810fd172105427f210a"),
    ], "reached")


def array_path(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    body = source_changes(folder)
    assert body.receiver == 2 and [f["name"] for f in body.records[2]["observed"]] == ["path_sym", "path_field", "path_imm"]
    changed_receipts(folder, receipt)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    reject_wasm(folder, receipt, [
        ("publish the member as the base", "2005ac210920074108", "2006ac210920074108"),
    ], "published")
    reject_wasm(folder, receipt, [
        ("ignore a direct write", "4106714100460541000b2108", "4104714100460541000b2108"),
        ("treat a global symbol as constant", "420a834200", "4208834200"),
        ("treat a mutable symbol as constant", "420a834200", "4202834200"),
        ("report a missing path as found", "370300410021040c000b20040b", "370300410121040c000b20040b"),
        ("publish into the program", "200241900210fd1741e5016a410810fd1721072006ac210c",
         "200041900210fd1741e5016a410810fd1721072006ac210c"),
    ], "opened")


def len_target(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    body = source_changes(folder)
    assert body.receiver == 2 and [f["name"] for f in body.records[2]["observed"]] == ["path_sym", "path_field", "path_imm"]
    changed_receipts(folder, receipt)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    reject_wasm(folder, receipt, [
        ("accept any flagged symbol as a builtin", "42c0008342005205", "42c0018342005205"),
        ("report a miss as found", "370300410021040c000b20040b", "370300410121040c000b20040b"),
        ("publish into the program", "200241900210fd1741e5016a410810fd172105427f210c",
         "200041900210fd1741e5016a410810fd172105427f210c"),
    ], "entry")
    reject_wasm(folder, receipt, [
        ("take the path of the next node", "41246a410410fd17410410fd17280200ac10e50d21040c010b",
         "41206a410410fd17410410fd17280200ac10e50d21040c010b"),
    ], "seventh")


def verify(work, compiler):
    cli = ROOT / "gooxedo"
    source = ROOT / "examples/record_answers"
    output = subprocess.check_output(
        [cli, "batch", source / "answers.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([cli, "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        folder = module.parent / f"function-{row['root']}"
        receipt = json.loads((folder / "receipt.json").read_bytes())
        source_changes(folder)
        changed_receipts(folder, receipt)
        subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
        reject_wasm(folder, receipt, CHANGES[receipt["function"]])
        if receipt["function"] == "publish_key":
            stale_reads(folder)
    unsupported(work, compiler)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as scratch:
        verify(Path(scratch), sys.argv[1])
