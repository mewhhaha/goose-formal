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
def path1() -> {run(once(),leaves(W.Round{0n,Nil{},add()})) == S.Fault{} : S.Value}:
  {==}

# Each round writes the counter at the same address, then restores the
# frame pointer. The second round reads through the address from the first.
def held() -> W.Code:
  body : W.Code = steps([W.Get{3n},W.Set{4n},W.ReadFrame{},W.Tee{2n},W.Small32{16n},W.Add32{},W.WriteFrame{},
    W.Get{2n},W.Get{1n},W.Store64{},W.Get{2n},W.Set{3n},W.Get{2n},W.WriteFrame{},
    W.Get{1n},W.Const64{1n},W.Add64{},W.Set{1n},W.Get{1n},W.Const64{2n},W.Eq64{},W.BrIf{1n},W.Br{0n}],W.End{})
  steps([W.Const64{0n},W.Set{1n},W.Small32{1n},W.Set{3n}],
    W.Block{W.Loop{body,W.End{}},steps([W.Get{0n},W.Get{4n},W.Load64{},W.Store64{}],W.End{})})
def frames(round: W.Plan) -> W.Plan:
  W.Switch{W.Scalars{},W.Keep{4n,W.Within{W.Turns{round},W.Switch{W.Scalars{},W.Keep{4n,W.Arrived{}}}}}}
def writes() -> W.Plan:
  W.Keep{12n,W.Switch{W.Reading{},W.Keep{11n,W.Arrived{}}}}
def path2() -> {run(held(),frames(W.Switch{W.Holding{},writes()})) == good(1n) : S.Value}:
  {==}
def path_retained() -> {run(held(),frames(W.Retain{W.Holding{},writes()})) == good(1n) : S.Value}:
  {==}

# A row of 16 bytes is held at the start of a frame of 32.
def row() -> W.Slot:
  W.Cell{0n,W.Long{3n},W.Cell{8n,W.Long{4n},W.Unknown{}}}
def copy(at: Nat) -> W.Slot:
  W.Record{16n,at,W.Held{W.held_cells(row(),0n)}}
def state() -> W.State:
  W.Copying{W.Saved{},32n,W.Unknown{}}
def next(i: W.Instr, s: W.Stack) -> W.Flow:
  W.held_ordinary(i,s,W.BaseLocals{},state(),1000n,1000n)
def holds(at: Nat) -> W.Slot:
  W.get(W.held_locals(W.SetAt{1n,W.Frame{at},W.BaseLocals{}},0n,16n,row()),1n)
def path3() -> {holds(8n) == copy(8n) : W.Slot}: {==}
def path4() -> {holds(16n) == W.Frame{16n} : W.Slot}: {==}
def path5() -> {next(W.Sub32{},W.Push{W.Flag{True{}},W.Push{W.Frame{16n},W.EmptyStack{}}}) == W.Trap{} : W.Flow}: {==}
def path6() -> {next(W.Add32{},W.Push{W.Small{8n},W.Push{copy(0n),W.EmptyStack{}}}) == W.Run{W.BaseLocals{},W.Push{copy(8n),W.EmptyStack{}},state()} : W.Flow}: {==}
def path7() -> {next(W.Add32{},W.Push{W.Small{8n},W.Push{copy(8n),W.EmptyStack{}}}) ==
  W.Fork{True{},W.Run{W.BaseLocals{},W.Push{W.Frame{16n},W.EmptyStack{}},state()},W.Trap{}} : W.Flow}: {==}
def path8() -> {next(W.Store64{},W.Push{W.Long{9n},W.Push{copy(8n),W.EmptyStack{}}}) == W.Trap{} : W.Flow}: {==}

# A round finds the free rows from the start of the loop, but an array with a new length has only its own.
def table(layout: W.Slot, xs: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Cell{0n,W.Header{40n,W.Rows{50n,8n,layout,xs}},W.Cell{4n,W.Long{5n},W.Unknown{}}}
def free(n: Nat) -> W.Slot:
  W.freed(W.Column{0n,0n,W.Dword{},W.Unknown{}},n)
def path9() -> {W.restocked_fields(table(free(1n),[[7n]]),W.free_fields(table(free(2n),Nil{}))) == table(free(2n),[[7n]]) : W.Slot}: {==}
def path10() -> {W.restocked_fields(table(W.Elastic{free(1n)},[[7n]]),W.free_fields(table(free(2n),Nil{}))) == table(W.Elastic{free(1n)},[[7n]]) : W.Slot}: {==}
def path11() -> {W.free_fields(table(W.Elastic{free(2n)},Nil{})) == [0n,0n] : List<&2,Nat>}: {==}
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
    # A callee can remove a row of the very table it also grows. Neither
    # effect authorizes a change to an unrelated table.
    def changes(field):
        effect = {"rows": [[2, 1]], "pops": [field]}
        fields = {2: {"table": {"row": 5, "append": True}}}
        return known.KnownCalls.known_effect(None, {"emission": effect}, [2], [], fields)

    change = changes(2)
    assert change["pushes"] == change["pops"] == [2] and not change["revises"]
    refuse("a pop from an unlisted table", lambda: changes(3))
    print("Read two loops that add a row in every round, and refused five other loops")


def machine(work):
    """The machine gives no answer where a plan or a frame would mislead it."""
    folder = work / "turns"
    folder.mkdir()
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copy(path, folder)
    source = folder / "Rounds.bend"
    changed = [
        ("path1", "== S.Fault{}", "== good(9n)"),
        ("path2", "W.Switch{W.Holding{},writes()})) == good(1n)",
                  "W.Switch{W.Holding{},writes()})) == good(0n)"),
        ("path_retained", "W.Retain{W.Holding{},writes()})) == good(1n)",
                          "W.Retain{W.Holding{},writes()})) == good(0n)"),
        ("path4", "holds(16n) == W.Frame{16n}", "holds(16n) == copy(16n)"),
        ("path10", "[[7n]]) : W.Slot}: {==}\ndef path11", "[[8n]]) : W.Slot}: {==}\ndef path11"),
    ]
    for law, old, new in [("", "", ""), *changed]:
        assert not old or MACHINE.count(old) == 1, old
        source.write_text(MACHINE.replace(old, new, 1) if old else MACHINE)
        run = subprocess.run(["bend", source.name, "--verdict"], capture_output=True, text=True, cwd=folder)
        if bool(old) == (run.returncode == 0) or old and f"Location: {law}\n" not in run.stdout + run.stderr:
            raise AssertionError((run.stdout + run.stderr)[-600:])
    print("A plan can't name the point between two rounds, and a reused frame address reads the new value")
    print("No store reaches a held row, and each round starts with the free rows of the first one")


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
        # These add a row in a round, which takes the free row to be there again in the next one.
        stated = any("Every round of a loop starts with all the free bytes" in x for x in receipt["assumptions"])
        assert stated == (receipt["function"] in ("find", "chase", "paces")), "a receipt hides what its loop assumes"
        reject_wasm(folder, receipt, WASM[receipt["function"]], "runs*")


if __name__ == "__main__":
    verify()
    with tempfile.TemporaryDirectory() as temporary:
        check_readers(Path(temporary), os.environ["GOOSEW"])
        machine(Path(temporary))
