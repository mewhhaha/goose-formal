"""Check which array helpers the projections inline, and reads during an enlargement."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

from trusted.capture import Selector

ROOT = Path(__file__).resolve().parents[1]

SOURCE = """root struct Maps { a: i32[>..] = [], b: i32[>..] = [] }

fn paged(x: i32[>..]&, y: i32[>..]&, k: i64, v: i64) {
    var off = x[k] as i64;
    if off < 0 { off = y.len; x[k] = off as i32; y.resize(off + 4, -1); }
    y[off] = v as i32;
}
fn one_write(x: i32[>..]&, y: i32[>..]&) { x.resize(y.len, -1); }
fn no_resize(x: i32[>..]&, y: i32[>..]&) { x[0] = 1; y[0] = 1; }
fn short(x: i32[>..]&, y: i32[>..]&, k: i64) { if k < 0 { return; } x.resize(k, -1); y[0] = 1; }
fn early(x: i32[>..]&, k: i64) { if k < 0 { return; } x.resize(k, -1); x[0] = 1; }
fn late(x: i32[>..]&, k: i64) { x.resize(k, -1); return; }
fn cleared(x: i32[>..]&, k: i64) { x.resize(k, -1); x.clear(); }
fn zeros(x: i32[>..]&, k: i64) { x.resize(k, 0); }
fn each(x: i32[>..]&, k: i64) { x.resize(k, -1); for i in 0..k { x[i] = 1; } }
fn nested(x: i32[>..]&, y: i32[>..]&, k: i64) { paged(x, y, k, k); x.resize(9, -1); }
recursive fn again(x: i32[>..]&, k: i64) { x.resize(k, -1); if k > 0 { again(x, k - 1); } }

export fn accepted(s: Maps&, k: i64, v: i64) { paged(s.a, s.b, k, v); }
export fn one_array_twice(s: Maps&, k: i64, v: i64) { paged(s.a, s.a, k, v); }
export fn early_return(s: Maps&, k: i64) { early(s.a, k); }
export fn final_return(s: Maps&, k: i64) { late(s.a, k); }
export fn other_builtin(s: Maps&, k: i64) { cleared(s.a, k); }
export fn other_fill(s: Maps&, k: i64) { zeros(s.a, k); }
export fn loop_helper(s: Maps&, k: i64) { each(s.a, k); }
export fn nested_helper(s: Maps&, k: i64) { nested(s.a, s.b, k); }
export fn recursive_helper(s: Maps&, k: i64) { again(s.a, k); }
fn main() {}
"""

REASONS = {
    "one_write": "expected updates to both arrays and a resize",
    "no_resize": "expected updates to both arrays and a resize",
    "short": "expected a void block",
    "nested": "expected an array update",
    "one_array_twice": "expected distinct arrays",
    "early_return": "expected a void block",
    "final_return": "expected a void block",
    "other_builtin": "expected an array update",
    "other_fill": "invalid table link",
    "loop_helper": "expected an array update",
    "nested_helper": "expected an array update",
    "recursive_helper": "unsupported function signature",
}

# Array 48 of a record is being enlarged. Array 24 has one row, or two
# after an earlier enlargement, and an earlier store set its first element.
LOADS = """import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

def view(k: Nat) -> W.Slot:
  W.Growable{k,W.Column{0n,0n,W.Dword{},W.Unknown{}}}

def fields(first: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Entry{24n,1n,W.Inline{W.Rows{0n,4n,view(24n),first}},
  W.Entry{48n,2n,W.Inline{W.Rows{0n,4n,view(48n),[[9n]]}},W.Unknown{}}}

def pending(first: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Cell{48n,W.Enlarge{W.Room{True{},1n,1n}},fields(first)}

def element(k: Nat, i: Nat, at: Nat) -> W.Stack:
  W.Push{W.Existing{i,W.RowData{4n,view(k)},at},W.EmptyStack{}}

def load(k: Nat, i: Nat, at: Nat, state: W.Slot) -> W.Flow:
  W.enlarge_step(W.Load32{0n},element(k,i,at),W.BaseLocals{},W.Saved{},state,1n,1n)

def loaded(v: Nat, state: W.Slot) -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{W.Full32{v},W.EmptyStack{}},W.Editing{W.Saved{},state}}

def after_store() -> {load(24n,0n,0n,fields([[7n]])) == loaded(7n,fields([[7n]])) : W.Flow}:
  {==}

def after_growth() -> {load(24n,1n,0n,fields([[7n],[8n]])) == loaded(8n,fields([[7n],[8n]])) : W.Flow}:
  {==}

def other_array_pending() -> {load(24n,0n,0n,pending([[7n]])) == loaded(7n,pending([[7n]])) : W.Flow}:
  {==}

def same_array_pending() -> {load(48n,0n,0n,pending([[7n]])) == W.Trap{} : W.Flow}:
  {==}

# Forming the address checks the index. Rows are never removed.
def past_the_end() ->
  {W.enlarge_step(W.Add32{},W.Push{W.Scaled{1n,4n},W.Push{W.RowBase{0n,4n,view(24n),[[7n]]},W.EmptyStack{}}},
    W.BaseLocals{},W.Saved{},fields([[7n]]),1n,1n) ==
   W.Fork{True{},W.Fork{False{},W.Run{W.BaseLocals{},element(24n,1n,0n),W.Editing{W.Saved{},fields([[7n]])}},W.Trap{}},W.Trap{}} : W.Flow}:
  {==}

def misaligned() -> {load(24n,0n,1n,fields([[7n]])) == W.Trap{} : W.Flow}:
  {==}
"""


def check_projection(work):
    path = Path(work) / "helpers.goose"
    path.write_text(SOURCE)
    cli = runpy.run_path(str(ROOT / "gooxedo"))
    compiler, _ = cli["compiler"]()
    _, _, data = cli["checked_ir"](compiler, path, None, True)
    lookup = Selector(json.loads(data))
    command = cli["extractor"].command(len(data))
    accepted = ("accepted", "paged")  # inlined and direct
    for name in (*accepted, *REASONS):
        root = lookup.select(name, None, 0)
        model = subprocess.run([*command, name, str(root["id"])], input=data, capture_output=True)
        assert (model.returncode == 0) == (name in accepted), (name, model.stderr)
        try:
            lookup.capture(name, None, 0)
        except ValueError as error:
            assert name in REASONS and REASONS[name] in str(error), (name, error)
        else:
            assert name in accepted, name
    print("Rejected", len(REASONS), "array helpers in both projections")


def check_loads(work):
    for library in (ROOT / "src").glob("*.bend"):
        shutil.copy(library, work)
    (Path(work) / "Loads.bend").write_text(LOADS)
    result = subprocess.run(["bend", "Loads.bend", "--verdict"], cwd=work, capture_output=True, text=True)
    assert result.returncode == 0, result.stdout + result.stderr
    print("Checked", LOADS.count("{==}"), "element reads during updates")


def check():
    with tempfile.TemporaryDirectory() as work:
        check_projection(work)
        check_loads(work)


if __name__ == "__main__":
    check()
