"""Prove, run and change loops whose rounds add rows, call writers or change several parts of a record."""
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import checked_rows, reject_wasm
from trusted import capture, kernel, known

FOLDER = ROOT / "examples/loop_writers"
WASM = {
    "find": [
        ("compare the link", "290308200151450d00", "290300200151450d00"),
        ("give the other answer", "410121020c03", "410021020c03"),
        ("go on after the new row", "0c030b0c00", "0c000b0c00"),
        ("add another link", "2009210a2001210b", "2001210a2001210b")],
    "chase": [
        ("follow the key", "6a29030021030c00", "6a29030821030c00"),
        ("stop at a positive key", "290308420053450d00", "290308420055450d00"),
        ("go on after the new row", "0c030b2000", "0c000b2000"),
        ("store the place in another field", "2007200437030002", "2007200437030802")],
    "renew": [
        ("change the key of a row", "210620082006370300", "210620082006370308"),
        ("count two", "42017c2105200820053703", "42027c2105200820053703"),
        ("skip a row", "200342017c21030c000b0b", "200342027c21030c000b0b"),
        ("add a row with another key", "200121032002210402", "200121032001210402")],
    "paces": [
        ("count two", "200342017c2103", "200342027c2103"),
        ("follow the key", "6a29030021040c00", "6a29030821040c00")],
    "either": [
        ("skip an element", "200942017c21090c000b0b", "200942027c21090c000b0b"),
        ("store the sum in another field", "20022008370308", "20022008370300")],
}
# Two bodies that the machine once ran with a wrong answer. `once` leaves its loop in the first round, and
# only a plan with the machine's own mark could run it again. `held` opens a frame in every round, and the
# code behind the loop reads the frame through the address of the round before.
MACHINE = """import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

def steps(xs: List<&2,W.Instr>, tail: W.Code) -> W.Code:
  match xs:
    case Nil{}: tail
    case x <> rest: W.Step{x,steps(rest,tail)}

def run(code: W.Code, plan: W.Plan) -> S.Value:
  W.run_looped(0n,0n,code,W.SetAt{0n,W.Record{1000n,0n,W.Cell{0n,W.Long{7n},W.Unknown{}}},W.BaseLocals{}},0n,plan,[0n],0n,1000n,5n,
    W.Trip{4n,W.NoTrips{},W.NoTrips{}},W.NoCallee{})
def good(n: Nat) -> S.Value:
  S.Good{S.Field{0n,S.Word{n},S.EmptyRecord{}}}

def once() -> W.Code:
  body : W.Code = steps([W.Get{0n},W.Get{0n},W.Load64{},W.Const64{1n},W.Add64{},W.Store64{},W.Br{1n},W.Br{0n}],W.End{})
  W.Block{W.Block{W.Loop{body,W.End{}},W.End{}},W.End{}}
def add() -> W.Plan:
  W.Switch{W.Scalars{},W.Keep{8n,W.Arrived{}}}
def leaves(last: W.Plan) -> W.Plan:
  W.Within{W.Within{W.Turns{add()},W.Within{W.Arrived{},last}},W.Within{W.Arrived{},W.Arrived{}}}
def path0() -> {run(once(),leaves(W.Arrived{})) == good(8n) : S.Value}:
  {==}
def path1() -> {run(once(),leaves(W.Round{add()})) == S.Fault{} : S.Value}:
  {==}

def held() -> W.Code:
  body : W.Code = steps([W.Get{3n},W.Set{4n},W.ReadFrame{},W.Tee{2n},W.Small32{16n},W.Add32{},W.WriteFrame{},
    W.Get{2n},W.Get{1n},W.Store64{},W.Get{2n},W.Set{3n},W.Get{2n},W.WriteFrame{},
    W.Get{1n},W.Const64{1n},W.Add64{},W.Set{1n},W.Get{1n},W.Const64{2n},W.Eq64{},W.BrIf{1n},W.Br{0n}],W.End{})
  steps([W.Const64{0n},W.Set{1n},W.Small32{1n},W.Set{3n}],
    W.Block{W.Loop{body,W.End{}},steps([W.Get{0n},W.Get{4n},W.Load64{},W.Store64{}],W.End{})})
def frames() -> W.Plan:
  round : W.Plan = W.Switch{W.Holding{},W.Keep{12n,W.Switch{W.Reading{},W.Keep{11n,W.Arrived{}}}}}
  W.Switch{W.Scalars{},W.Keep{4n,W.Within{W.Turns{round},W.Switch{W.Scalars{},W.Keep{4n,W.Arrived{}}}}}}
def path2() -> {run(held(),frames()) == S.Fault{} : S.Value}:
  {==}
"""
READ = """
struct Row { next: i64, key: i64 }
struct Book { count: i64, last: i64, rows: Row[>..]&, old: i64[>..]& }
struct Ends { first: i64, last: i64 }
fn note(b: Book&, v: i64) { b.rows.push(Row { next: v, key: v }); b.count += 1; }
fn every(b: Book&) { for i in 0..b.old.len { note(b, b.old[i]); } }
fn until(b: Book&, n: i64) -> i64 {
    var i = 0;
    while i < b.old.len { if b.old[i] == n { note(b, i); return i; } b.last = i; i++; }
    return -1;
}
fn upto(b: Book&, n: i64) { for i in 0..n { note(b, i); } }
fn beside(b: Book&, e: Ends&) { for i in 0..b.old.len { note(b, i); e.last = i; } }
fn grown(b: Book&) { for i in 0..b.rows.len { note(b, i); } }
fn nested(b: Book&) { for i in 0..b.old.len { for j in 0..b.old.len { note(b, j); } b.last = i; } }
fn kept(b: Book&, n: i64) { let r: const Row& = b.rows[n]; for i in 0..b.old.len { note(b, i); } b.last = r.key; }
"""


def refuse(label, action):
    try:
        action()
    except (ValueError, KeyError):
        return
    raise AssertionError(f"accepted {label}")


def forged(folder, receipt):
    """The audit reads again how many rows a function can add."""
    name, archived, signature = receipt["function"], json.loads((folder / "capture.json").read_bytes()), receipt["signature"]
    text = (folder / "Proof.bendtt").read_text()
    [[field, rows]] = signature["emission"]["rows"]
    assert rows == (1 if name in ("renew", "either") else capture.UNLIMITED)

    def audit(change=lambda emission, target: None):
        cap, sig, target = (copy.deepcopy(x) for x in (archived, signature, receipt["wasm"]))
        for source in (cap["functions"][0], sig):
            change(source["emission"], target)
        kernel.audit_inputs(text, sig, cap, name, target)

    audit()
    wrong = [[], [[field, 0]], [[field, -2]], [[field, True]], [[field, 1.0]], [[field + 1, rows]], [[field, rows], [field + 1, rows]]]
    for listed in wrong:
        refuse(f"{name} with the rows {listed}", lambda: audit(lambda emission, target: emission.update(rows=listed)))
    refuse("no added rows", lambda: audit(lambda emission, target: emission.update(pushes=[])))
    # The free rows that the statement asks for belong to the array that grows.
    refuse("room in another field", lambda: audit(
        lambda emission, target: target["procedure"].update(rows=[[at + 8, n] for at, n in target["procedure"]["rows"]])))
    print(name, "rejected", len(wrong) + 2, "other lists of added rows")


def check_readers(work, compiler):
    """Both readers agree on such loops. No caller builds on a proof with an unknown number of rows."""
    path = work / "refused.goose"
    path.write_text(READ)
    ir = json.loads(subprocess.check_output([compiler, "--library", "--check", "--dump-ir", path]))
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    for name in ("every", "until", "upto", "beside", "grown", "nested", "kept"):
        second = subprocess.run([ROOT / "gooxedo", "model", "--library", path, name], capture_output=True)
        try:
            rows = capture.capture_root(ir, roots[name]).emission["rows"]
        except ValueError:
            rows = None
        assert (rows is None) == (second.returncode != 0), (name, second.stderr)
        assert rows == ([[2, capture.UNLIMITED]] if name in ("every", "until") else None), (name, rows)
    try:
        known.KnownCalls.known_effect(None, {"emission": {"rows": [[2, capture.UNLIMITED]]}}, {}, [], [])
    except ValueError as error:
        assert "unknown number of rows" in str(error), error
    else:
        raise AssertionError("accepted a call that adds an unknown number of rows")
    print("Read two loops that add a row in every round, and refused five other loops")


def machine(work):
    """The machine gives no answer where a plan or a frame would mislead it."""
    folder = work / "turns"
    folder.mkdir()
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copy(path, folder)
    source = folder / "Rounds.bend"
    for text, valid in ((MACHINE, True), (MACHINE.replace("== S.Fault{}", "== good(9n)", 1), False),
                        (MACHINE.replace("held(),frames()) == S.Fault{}", "held(),frames()) == good(0n)"), False)):
        source.write_text(text)
        run = subprocess.run(["bend", source.name, "--verdict"], capture_output=True, text=True, cwd=folder)
        if valid != (run.returncode == 0) or not valid and "Location: path" not in run.stdout + run.stderr:
            raise AssertionError((run.stdout + run.stderr)[-600:])
    print("A plan can't name the point between two rounds, and no round reads what an earlier one held in its frame")


def verify():
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", FOLDER / "turns.goose", FOLDER / "turns-plan.json", "--wasm", "-O2"], text=True)
    receipts = [Path(line) for line in output.splitlines() if line.endswith("receipt.json")]
    assert len(receipts) == len(WASM)
    for path in receipts:
        folder = path.parent
        subprocess.run([ROOT / "gooxedo", "replay", path, "--require-current"], check=True)
        receipt = json.loads(path.read_bytes())
        subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
        checked_rows(folder)
        forged(folder, receipt)
        reject_wasm(folder, receipt, WASM[receipt["function"]], "runs*")


if __name__ == "__main__":
    verify()
    with tempfile.TemporaryDirectory() as temporary:
        check_readers(Path(temporary), os.environ["GOOSEW"])
        machine(Path(temporary))
