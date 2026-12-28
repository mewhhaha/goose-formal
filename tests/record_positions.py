"""Prove, run and change functions whose record references stand behind other parameters."""
import copy
import json
from pathlib import Path
import subprocess
import tempfile

import scan_flags
from changes import checked_rows, reject_wasm
from trusted import capture, kernel

ROOT = Path(__file__).resolve().parents[1]
# The order of the inputs, and for each record its declared position.
PLACES = {"total": ([1, 3], [0, 2]), "note": ([1, 2], [0]), "relay": ([0, 2], [1]),
          "both": ([1, 3], [0, 2]), "settle": ([1, 2], [0])}
WASM = {
    "total": [("read the other record", "2003290308", "2001290308"), ("read the state twice", "2001290300", "2003290300")],
    "note": [("test the state", "20012d0008", "20022d0008"), ("write the log", "2002210320012903002104", "2001210320012903002104")],
    "relay": [("test the state", "20042d0008", "20002d0008"), ("write the log", "20052106", "20042106")],
    "both": [("write the state first", "2001210520002106", "2003210520002106"),
             ("ignore the flag", "2004450d00", "2004450d01")],
    "settle": [("test the state", "20012d0008", "20022d0008"), ("write the log", "200221042000", "200121042000")],
}


def reject(why, action):
    try:
        action()
    except (ValueError, KeyError) as exc:
        assert why in str(exc), exc
    else:
        raise AssertionError(f"accepted {why}")


def reject_legacy_slice(receipt, audit):
    """The slice obligations must survive even when replay allows older formats."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "receipt.json"
        for version in (5 if "contracts" in receipt else 4, 6, 7):
            path.write_text(json.dumps({**receipt, "format": version}))
            for kernel_only in (False, True):
                reject("a writable slice or byte-slice table requires a format 8 receipt",
                       lambda: audit(path, kernel_only=kernel_only, current=False))


def archives(folder, receipt):
    """The kernel places each record by its declared parameter, not by the order of the inputs."""
    signature = receipt["signature"]
    text = (folder / "Proof.bendtt").read_text()
    archived = json.loads((folder / "capture.json").read_bytes())
    records, values = PLACES[receipt["function"]]
    entry = archived["functions"][0]
    assert (capture.record_positions(entry), capture.value_positions(entry)) == (records, values)

    def audit(change=lambda cap, sig: None):
        cap, sig = copy.deepcopy(archived), copy.deepcopy(signature)
        change(cap, sig)
        return lambda: kernel.audit_inputs(text, sig, cap, receipt["function"], receipt["wasm"])

    audit()()

    def moved(cap, sig):
        params = cap["functions"][0]["params"]
        i, j = records[0], values[0]
        params[i], params[j] = params[j], params[i]

    def exchanged(cap, sig):
        for source in (cap["functions"][0], sig):
            first = source["projected"]
            other, = first.pop("others")
            source["projected"] = {**other, "others": [first]}

    def table_update(cap, sig):
        cap["functions"][0]["guarded_push"] = True

    reject("", audit(moved))
    reject("invalid output record index" if "receiver" in signature else "invalid projected record argument", audit(exchanged))
    if receipt["function"] in ("note", "both"):
        reject("leading record" if receipt["function"] == "note" else "written records", audit(table_update))
    print(receipt["function"], "rejected records at other parameters")


def verify():
    source = ROOT / "examples/record_positions"
    for level in ("-O0", "-O2"):
        output = subprocess.check_output(
            [ROOT / "gooxedo", "batch", source / "records.goose", source / "plan.json", "--wasm", level,
             "--complete", "--check-calls"], text=True)
        module = Path(output.splitlines()[-1])
        rows = json.loads(module.read_bytes())["functions"]
        assert len(rows) == len(PLACES)
        for row in rows:
            folder = module.parent / f"function-{row['root']}"
            receipt = json.loads((folder / "receipt.json").read_bytes())
            subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
            if level == "-O0":
                continue
            checked_rows(folder)
            archives(folder, receipt)
            reject_wasm(folder, receipt, WASM[receipt["function"]], "execution")
    subprocess.run([ROOT / "gooxedo", "replay", module, "--require-current", "--check-calls"], check=True)


def positions(work, compiler):
    """Compare both models of more shapes. Profiles that look for their record in the first slot refuse another one."""
    bad = work / "positions.goose"
    bad.write_text("""import os;
struct Row { value: i64, on: bool }
struct Table { rows: Row[>..]&, used: i64 }
struct Span { text: const u8[:], pos: i64 }
struct State { current: i64, extra: i64 }
fn mark(i: i64, t: Table&) { t.rows[i].value = 1; }
fn first(t: Table&, i: i64) { t.rows[i].value = 1; }
fn read(i: i64, t: const Table&) -> i64 { return t.rows[i].value; }
fn find(i: i64, t: const Table&) -> i64 {
    var j = i;
    while j >= 0 && !t.rows[j].on { j = t.rows[j].value; }
    return j;
}
fn listed(k: i64, rows: const Row[>..]&, i: i64) -> i64 { return rows[i].value + k; }
fn at(k: i64, s: const Span&) -> i64 { return s.pos + k; }
fn size(text: const u8[:], s: State&) { s.extra = text.len; }
fn feed(text: const u8[:], k: i64, s: State&) { size(text, s); s.current = k; }
fn warn(text: const u8[:]) { write_stderr(text); }
fn report(a: i64, b: i64, s: State&) { warn("late"); s.extra = a; s.current = b; }
fn beside(s: State&, a: i64, t: const Table&) { warn("late"); s.extra = t.used + a; }
fn spaces(s: const u8[:]) -> i64 { var i = 0; while i < s.len && s[i] == ' ' { i++; } return i; }
fn skip(s: State&, text: const u8[:]) { s.extra = spaces(text); }
fn skipped(text: const u8[:], s: State&) { s.extra = spaces(text); }
fn absorb(text: const u8[:], s: State&) { var i = 0; while i < text.len { s.current += 1; i++; } s.extra = 1; }
""")
    ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", bad]))

    def root(name):
        tokens = [(n["id"], ir["tokens"][n["token"]]) for n in ir["nodes"] if n["kind"] == 3]
        found, = [i for i, t in tokens if t["text"] == name and ir["sources"][t["source"]] == str(bad)]
        return found
    for name in ("first", "read", "find", "at", "listed", "size", "feed", "report", "skip", "skipped"):
        capture.capture_root(ir, root(name))
        goals = subprocess.run([ROOT / "gooxedo", "goals", bad, name, "--module", bad, "--wasm", "-O2"], capture_output=True, text=True)
        assert goals.returncode == 0, (name, goals.stderr)
        # A loop needs an induction from the user's proof.
        if name not in ("find", "skip", "skipped"):
            scan_flags.translated(Path(goals.stdout.strip()))
    for name, why in (("mark", "expected a leading record"), ("beside", "expected one output call"),
                      ("absorb", "expected a leading record")):
        reject(why, lambda: capture.capture_root(ir, root(name)))
        run = subprocess.run([ROOT / "gooxedo", "goals", bad, name, "--module", bad, "--wasm", "-O2"], capture_output=True, text=True)
        assert run.returncode == 1 and "Traceback" not in run.stderr, run.stderr
    print("rejected updates that need a leading record")
