"""Prove, run and change functions that build and return a record."""
import copy
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

from changes import checked_rows, reject_wasm
from record_positions import reject
import proof_drafts
import proof_paths
from trusted import capture, kernel, wasm
from trusted.layout import Reader

ROOT = Path(__file__).resolve().parents[1]
CURSOR = "The extra output address denotes a writable 16-byte cursor disjoint from all inputs."
SOURCE = ROOT / "examples/built_records"
WASM = {
    "make": [("write another field", "20032000360200", "20032000360204"),
             ("change a default", "20034100360204", "20034101360204"),
             ("return another address", "0c000b2003", "0c000b2000")],
    "either": [("change a constant", "20034107360200", "20034106360200"),
               ("choose the other number", "200020014c0d", "200020014e0d"),
               ("invert a flag", "2001463a0011", "2001473a0011")],
    "merge": [("read another flag", "20012d0010", "20012d0011"),
              ("change an alternative", "41010520012d00110b", "41000520012d00110b"),
              ("write another field", "200520073703080b", "200520073703000b")],
    "settle": [("read another field of the frame", "200428020420014c", "200428020020014c"),
               ("write another field of the frame", "2006360204200421", "2006360200200421"),
               ("write one byte of a number", "2006360204200421", "20063a0004200421"),
               ("copy too little into the frame", "200520064112", "200520064111"),
               ("copy too little into the result", "200220044112", "200220044111"),
               ("return the frame", "200221042003", "200321042003"),
               ("keep the frame", "200324002004", "200424002004")],
}


def result_scope(folder, receipt, size, name):
    """The output buffer must fit the actual packed record, disjoint from all other data."""
    cli = runpy.run_path(str(ROOT / "gooxedo"))
    captured = capture.replay_rows(folder)
    verify = cli["audit_result_scope"]
    verify(receipt, captured)
    start = "The extra output address denotes a writable "
    address = f"{start}{size}-byte {name} record"
    expected = address + " disjoint from all inputs, their tables and the frame."
    saved = receipt["assumptions"]
    assert [s for s in saved if s.startswith(start)] == [expected]
    assert not any("16-byte cursor" in s for s in saved)
    i = saved.index(expected)
    for replacement in ([], [CURSOR], [address + "."],
                        [expected.replace(f"{size}-byte", "1-byte")], [expected.replace(name, "Other")]):
        changed = saved[:i] + replacement + saved[i+1:]
        reject("record result assumptions mismatch", lambda: verify({**receipt, "assumptions": changed}, captured))
    reject("record result excluded mismatch", lambda: verify({**receipt, "excluded": []}, captured))

    # The physical calling convention is checked against the actual module.
    module = (folder / "Module.wasm").read_bytes()
    target = {**receipt["wasm"], "result_abi": "direct"}
    reject("wrong record result ABI", lambda: kernel.audit_layout(module, target, captured.evidence["functions"]))
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "receipt.json"
        path.write_text(json.dumps({**receipt, "format": 7}))
        reject("a returned record requires a format 8 receipt", lambda: cli["audit_archive"](path, True, False))


def stale_result(folder, receipt):
    """Both replay modes refuse the old cursor claim with an otherwise valid proof."""
    changed = copy.deepcopy(receipt)
    i, = [i for i, s in enumerate(changed["assumptions"]) if "18-byte Span record" in s]
    changed["assumptions"][i] = CURSOR
    with tempfile.NamedTemporaryFile("w", dir=folder, suffix=".json") as out:
        json.dump(changed, out)
        out.flush()
        for flags in ([], ["--kernel-only"]):
            trial = subprocess.run([ROOT / "gooxedo", "replay", out.name, "--require-current", *flags],
                                   text=True, capture_output=True)
            assert trial.returncode and "record result assumptions mismatch" in trial.stdout + trial.stderr


def archives(folder, receipt):
    """The kernel rebuilds the layout and refuses any other effect beside it."""
    text = (folder / "Proof.bendtt").read_text()
    archived = json.loads((folder / "capture.json").read_bytes())
    layout = archived["functions"][0]["built"]

    def audit(change=lambda root, cap: None, both=True):
        cap, sig = copy.deepcopy(archived), copy.deepcopy(receipt["signature"])
        change(cap["functions"][0], cap)
        if both and "built" in cap["functions"][0]:
            sig["built"] = copy.deepcopy(cap["functions"][0]["built"])
        return lambda: kernel.audit_inputs(text, sig, cap, receipt["function"], receipt["wasm"])

    audit()()

    def layouts(**new):
        return audit(lambda root, cap: root["built"].update(new))

    wrong = {
        "bytes": layout["bytes"] + 1,
        "offsets": [*layout["offsets"][:-1], layout["offsets"][-1] + 1],
        "fields": layout["fields"][:-1],
        "types": [4, *layout["types"][1:-1], 4],
        "name": "Other",
        "declaration": layout["declaration"] + 1,
        "literals": layout["literals"] + [{"item": 0, "declaration": layout["declaration"]}],
    }
    for key, value in wrong.items():
        reject("layout of a returned record", layouts(**{key: value}))
    # Leave out one field everywhere at once.
    reject("layout of a returned record", layouts(**{k: layout[k][:-1] for k in ("fields", "types", "offsets")},
                                                 bytes=layout["offsets"][-1]))
    if "local" in layout:
        reject("layout of a returned record", layouts(local=layout["local"] + 1))
        reject("", audit(lambda root, cap: root["built"].pop("local")))
    else:
        reject("layout of a returned record", layouts(local=layout["fields"][0]))
    # An input of the same type can be refused first.
    reject("", layouts(id=layout["id"] + 1))
    reject("", audit(lambda root, cap: root.pop("built")))
    reject("", audit(lambda root, cap: root["built"].update(bytes=1), both=False))

    # The archived declaration cannot move a field either.
    def moved(root, cap):
        field, = [n for n in cap["nodes"] if n["id"] == layout["fields"][-1]]
        field["integer"] += 1
    reject("field layout", audit(moved))
    for key in ("stores", "revision", "keyed", "receiver", "a new kind of update"):
        reject("", audit(lambda root, cap: root.update({key: []})))
    print(receipt["function"], "rejected forged layouts of a returned record")


def relearn(folder, receipt, cases, captured):
    """A new proof for the changed code fails as well, so the rules tell the difference."""
    target = receipt["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    body = data[target["instruction_offset"]:target["end_offset"]]

    def quote(raw):
        return wasm.Body.read(Reader(raw), dict(target["calls"]).get, [], None, False, 0, False).declaration(None)

    def run(*command, cwd):
        subprocess.run(command, cwd=cwd, check=True, capture_output=True)

    kinds = {f"p{i}": captured.param_type(i) for i in range(len(captured.parameters))}
    names = [*kinds, *captured.record_pointers, *captured.table_pointers, "dest", "m"]
    kinds = {n: kinds.get(n, "Nat") for n in names}
    source = (folder / "Target.bend").read_text()
    assert source.count(quote(body)) == 1
    for label, old, new in [("nothing", "", ""), *cases]:
        changed = source.replace(quote(body), quote(body.replace(bytes.fromhex(old), bytes.fromhex(new)) if old else body))
        with tempfile.TemporaryDirectory() as work:
            case = Path(work) / "proof"
            shutil.copytree(folder, case)
            (case / "Target.bend").write_text(changed)
            modules = {"Capture.bend": (case / "Capture.bend").read_text(), "Target.bend": changed}
            try:
                book = proof_paths.inspect(shutil.which("bend"), run, ROOT / "src", modules, None)
                proof = proof_paths.bounded(lambda: proof_drafts.proof(book, captured, changed, names, kinds))
            except proof_paths.Unsupported:
                assert old, label
                continue
            (case / "BACKEND.bend").write_text(proof)
            verdict = subprocess.run(["bend", "BACKEND.bend"], cwd=case, capture_output=True, text=True)
            output = verdict.stdout + verdict.stderr
            # The laws about the bytes are open here. Only the new steps matter.
            assert ("BACKEND.bend:" in output) == bool(old), (label, output[-600:])
    print(receipt["function"], "has no new proof for", len(cases), "changes of its code")


def copies():
    """A copy keeps the width of every field, or it is refused."""
    with tempfile.TemporaryDirectory() as work:
        for file in [*(ROOT / "src").glob("*.bend"), ROOT / "tests/RecordCopies.bend"]:
            shutil.copy(file, work)
        result = subprocess.run(["bend", "RecordCopies.bend"], cwd=work, capture_output=True, text=True)
    assert result.returncode == 0 and "ALL PROOFS CHECK" in result.stdout + result.stderr, result.stdout + result.stderr
    print("Checked the copies in tests/RecordCopies.bend")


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
            result_scope(folder, receipt, 18, "Span")
            if level == "-O0":
                continue
            _, _, captured = checked_rows(folder)
            archives(folder, receipt)
            if receipt["function"] == "make":
                stale_result(folder, receipt)
            cases = WASM[receipt["function"]]
            reject_wasm(folder, receipt, cases)
            if "local" in receipt["signature"]["built"]:
                relearn(folder, receipt, cases, captured)
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)


def unsupported(work, compiler):
    """Other effects, nested records and unusual uses of the local stay outside the profile."""
    bad = work / "built.goose"
    bad.write_text("""struct Pair { a: i64, b: i64 }
struct Outer { p: Pair, c: i64 }
struct Narrow { a: i64, b: i16 }
struct Token { a: i64, source: u16 }
struct State { current: i64, extra: i64 }
fn nested(x: i64) -> Outer { return Outer { p: Pair { a: x, b: x }, c: x }; }
fn narrow(x: i64) -> Narrow { return Narrow { a: x, b: 1 }; }
fn token(x: i64) -> Token { return Token { a: x, source: 1 }; }
fn stores(s: State&, x: i64) -> Pair { s.current = x; return Pair { a: x, b: x }; }
fn twice(p: Pair, x: i64) -> Pair { var q = p; var r = p; q.a = x; r.b = q.a; return r; }
fn other(p: Pair, q: Pair, x: i64) -> Pair { var r = p; r.a = x; return q; }
fn again(p: Pair, q: Pair, x: i64) -> Pair { var r = p; r.a = x; r = q; return r; }
fn looped(p: Pair, x: i64) -> Pair { var r = p; for i in 0..x { r.a = i; } return r; }
fn early(p: Pair, x: i64) -> Pair { var r = p; if x > 0 { return r; } r.a = x; return r; }
fn pair(x: i64) -> Pair { return Pair { a: x, b: 2 }; }
fn passed(x: i64) -> Pair { return pair(x); }
""")
    ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", bad]))
    for name in ("nested", "narrow", "token", "stores", "twice", "other", "again", "looped", "early", "passed"):
        root, = [n["id"] for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == name
                 and ir["sources"][ir["tokens"][n["token"]]["source"]] == str(bad)]
        reject("", lambda: capture.capture_root(ir, root))
        run = subprocess.run([ROOT / "gooxedo", "goals", bad, name, "--module", bad, "--wasm", "-O2"], capture_output=True, text=True)
        assert run.returncode == 1 and "Traceback" not in run.stderr, (name, run.stderr)
    print("rejected other effects and local records outside the profile")


def wrong_answers(work):
    """Every field of the answer is compared, and an addition needs its condition."""
    plan = {item["function"]: item for item in json.loads((SOURCE / "plan.json").read_text())}
    for name, at, new in (("make", 5, True), ("either", 1, 8), ("either", 3, 0)):
        answer = copy.deepcopy(plan[name]["returns"])
        answer[at][1] = new
        run = subprocess.run([ROOT / "gooxedo", "verify", SOURCE / "records.goose", name, "--auto", "--returns", json.dumps(answer)],
                             capture_output=True, text=True)
        assert run.returncode == 1 and "Traceback" not in run.stderr, run.stderr
    adds = work / "adds.goose"
    adds.write_text("""struct Pair { a: i32, b: i32 }
fn moved(p: Pair, by: i32) -> Pair { var r = p; if r.a > 0 { r.a += by; } return r; }
""")
    fits = work / "fits.json"
    fits.write_text(json.dumps([{"function": "moved", "requires": [
        "if", ["signed>", ["field", "p", "a"], 0], ["defined", ["i32.add", ["field", "p", "a"], "by"]], True]}]))
    for flags, code in (([], 1), (["--contracts", fits], 0)):
        run = subprocess.run([ROOT / "gooxedo", "verify", adds, "moved", "--auto", *flags], capture_output=True, text=True)
        assert run.returncode == code and "Traceback" not in run.stderr, (flags, run.stdout[-500:], run.stderr[-500:])
    print("rejected wrong fields and an addition without its condition")


if __name__ == "__main__":
    copies()
    verify()
    with tempfile.TemporaryDirectory() as folder:
        unsupported(Path(folder), sys.argv[1])
        wrong_answers(Path(folder))
