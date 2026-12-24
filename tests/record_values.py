"""Prove, run and change functions that take a record by value."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from changes import checked_rows, reject_wasm
from record_positions import reject
from trusted import capture, kernel

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "examples/record_values"
WASM = {
    "weight": [("read another field", "200041096a", "200041016a")],
    "tail": [("read another field", "200141096a", "200141016a")],
    "first": [("read the other record", "20011012", "20001012"), ("read another field", "200041096a", "200041016a")],
    "level": [("test the table", "20012d0000", "20002d0000"), ("compare with zero", "2e0100410146", "2e0100410046")],
    "heavy": [("read another column", "101241026a", "101241006a"), ("read another field", "200141096a", "200141016a")],
    "same": [("compare a record with itself", "200141016a", "200041016a")],
}


def archives(folder, receipt):
    """The kernel tells a value from a reference and refuses writes beside a value."""
    signature = receipt["signature"]
    text = (folder / "Proof.bendtt").read_text()
    archived = json.loads((folder / "capture.json").read_bytes())

    def audit(change=lambda record, cap: None, both=True):
        cap, sig = copy.deepcopy(archived), copy.deepcopy(signature)
        change(cap["functions"][0]["projected"], cap)
        if both:
            sig["projected"] = copy.deepcopy(cap["functions"][0]["projected"])
        return lambda: kernel.audit_inputs(text, sig, cap, receipt["function"], receipt["wasm"])

    audit()()
    records = capture.projected_records(archived["functions"][0])
    values = [i for i, r in enumerate(records) if capture.by_value(r)]
    assert values and all(capture.read_only(records[i]) for i in values)

    def at(record, i):
        return [record, *record.get("others", [])][i]

    for i in range(len(records)):
        def renamed(record, cap):
            item = at(record, i)
            item["name"] = item["name"].removesuffix("&") if item["name"].endswith("&") else item["name"] + "&"

        def relinked(record, cap):
            item = at(record, i)
            item["id"] = item["element"] + 1 if i in values else item["element"]
        reject("differs from how it is passed", audit(renamed))
        reject("", audit(relinked))
        reject("", audit(renamed, both=False))
    for key in ("stores", "revision", "keyed", "writer", "receiver", "link"):
        reject("", audit(lambda record, cap: cap["functions"][0].update({key: []})))
    # Evidence that the kernel does not know is refused beside a value.
    reject("beside a record passed by value",
           audit(lambda record, cap: cap["functions"][0].update({"a new kind of update": []})))
    reject("", audit(lambda record, cap: cap["functions"][0].update({"reference": {"name": "i64&"}})))
    # The kernel also looks at the functions that this one calls.
    reject("beside a record passed by value",
           audit(lambda record, cap: cap["functions"].append({**copy.deepcopy(cap["functions"][0]), "stores": [0]})))
    print(receipt["function"], "rejected forged records passed by value")


def verify():
    for level in ("-O0", "-O2"):
        output = subprocess.check_output(
            [ROOT / "gooxedo", "batch", SOURCE / "records.goose", SOURCE / "plan.json", "--wasm", level,
             "--complete", "--check-calls"], text=True)
        module = Path(output.splitlines()[-1])
        rows = json.loads(module.read_bytes())["functions"]
        assert len(rows) == len(WASM)
        for row in rows:
            folder = module.parent / f"function-{row['root']}"
            receipt = json.loads((folder / "receipt.json").read_bytes())
            subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
            if level == "-O0":
                continue
            checked_rows(folder)
            archives(folder, receipt)
            name = receipt["function"]
            # The law is named by its module when the proof sits in another file.
            reject_wasm(folder, receipt, WASM[name], "execution" if name in ("weight", "tail", "first") else "Target.execution")
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)


def unsupported(work, compiler):
    """Copies and results of record type stay outside the profile. A write beside a record does not."""
    bad = work / "values.goose"
    bad.write_text("""struct Item { on: bool, row: i64, weight: i64 }
struct State { current: i64, extra: i64 }
fn put(it: Item, s: State&) -> bool { s.current = it.weight; return true; }
fn keep(it: Item, s: State&) { s.current = it.weight; }
fn set(s: State&, w: i64) -> bool { s.current = w; return true; }
fn late(s: State&, it: Item) -> bool { return set(s, it.weight); }
fn cell(it: Item, at: i64&) -> bool { at = it.weight; return true; }
fn behind(at: i64&, it: Item) -> bool { at = it.weight; return true; }
fn copied(it: Item) -> Item { return it; }
fn weight(it: Item, extra: i64) -> i64 { return if it.on { it.weight } else { extra }; }
fn handed(it: Item, extra: i64) -> i64 { return weight(it, extra); }
""")
    ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", bad]))

    def root(name):
        found, = [n["id"] for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == name
                  and ir["sources"][ir["tokens"][n["token"]]["source"]] == str(bad)]
        return found
    for name in ("keep", "cell", "copied"):
        # Both readers know a record as a result, and Python also knows the number behind `at`.
        # The Wasm rules have no copy of a record, and the Goose reader refuses the number.
        if name == "keep":
            reject("unsupported type", lambda: capture.capture_root(ir, root(name)))
        else:
            capture.capture_root(ir, root(name))
        run = subprocess.run([ROOT / "gooxedo", "goals", bad, name, "--module", bad, "--wasm", "-O2"], capture_output=True, text=True)
        assert run.returncode == 1 and "Traceback" not in run.stderr, (name, run.stderr)
    # A write of one field is read one statement at a time.
    for name in ("put", "late", "behind"):
        out = subprocess.check_output([ROOT / "gooxedo", "verify", bad, name, "--module", bad, "--auto", "--wasm", "-O2"], text=True)
        subprocess.run(["node", ROOT / "tests/wasm.mjs", Path(out.splitlines()[-1]).parent], check=True)
    # The machine copies a value that is handed on. No rule covers the copy.
    capture.capture_root(ir, root("handed"))
    for flags in ([], ["--wasm", "-O2"]):
        run = subprocess.run([ROOT / "gooxedo", "verify", bad, "handed", "--module", bad, "--auto", *flags], capture_output=True, text=True)
        assert run.returncode == bool(flags) and "Traceback" not in run.stderr, run.stderr
    assert "Target" in run.stderr, run.stderr
    print("rejected results and copies beside a record passed by value, and ran three writes")


def conditions(work):
    """The row bound is needed, and a wrong answer is not accepted."""
    plan = {item["function"]: item for item in json.loads((SOURCE / "plan.json").read_text())}
    item = plan["level"]
    free = work / "free.json"
    free.write_text(json.dumps([{"function": "level", "requires": True}]))
    flipped = ["!", item["returns"]]
    for contract, answer in ((free, item["returns"]), (SOURCE / item["contracts"], flipped)):
        run = subprocess.run([ROOT / "gooxedo", "verify", SOURCE / "records.goose", "level", "--contracts", contract,
                              "--returns", json.dumps(answer)], capture_output=True, text=True)
        assert run.returncode == 1 and "Traceback" not in run.stderr, run.stderr
        assert "could not prove the remaining branch" in run.stderr, run.stderr
    print("rejected a missing row bound and a wrong answer")


if __name__ == "__main__":
    verify()
    with tempfile.TemporaryDirectory() as folder:
        unsupported(Path(folder), sys.argv[1])
        conditions(Path(folder))
