import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# Two arrays with their own arenas. The states below are ones that the
# compiled code of a single push never reaches, so test them directly.
def array(+offset: Nat, ordinal: Nat, end: W.Slot, xs: List<&2,List<&2,Nat>>, rest: W.Slot) -> W.Slot:
  W.Entry{offset,ordinal,W.Inline{W.Rows{64n,4n,W.SliceAt{offset,W.Column{0n,0n,W.Dword{},end}},xs}},rest}

def state(first: W.Slot, second: W.Slot, +xs: List<&2,List<&2,Nat>>) -> W.State:
  W.Editing{W.Saved{},array(0n,0n,first,xs,array(24n,1n,second,xs,W.Unknown{}))}

def room() -> W.Slot:
  W.Append{W.Spare{True{}}}

def filled(arena: Bool, x: Nat) -> W.Slot:
  W.Append{W.Placed{arena,x}}

def free(key: Nat) -> W.Slot:
  W.Append{W.FreeRow{key,W.Dword{}}}

def step(i: W.Instr, a: W.Slot, b: W.Slot, st: W.State) -> W.Flow:
  W.step(i,W.Push{a,W.Push{b,W.EmptyStack{}}},W.BaseLocals{},st,0n)

# An element without a length is no unchanged record.
law unfinished:
  for arena: Bool
  for x: Nat
  for +xs: List<&2,List<&2,Nat>>
  {W.observe(W.Run{W.BaseLocals{},W.EmptyStack{},state(room(),filled(arena,x),xs)}) == S.Fault{} : S.Value}

def unfinished(arena,x,xs):
  {==}

law untouched:
  for +xs: List<&2,List<&2,Nat>>
  {W.observe(W.Run{W.BaseLocals{},W.EmptyStack{},state(room(),room(),xs)}) ==
   S.Good{S.Field{0n,S.Table{xs},S.Field{1n,S.Table{xs},S.EmptyRecord{}}}} : S.Value}

def untouched(xs):
  {==}

# The cursor of one array says nothing about the arena of another.
law other_floor:
  for +xs: List<&2,List<&2,Nat>>
  {step(W.Lt32{},W.Append{W.LowEnd{0n}},free(24n),state(room(),room(),xs)) == W.Fork{False{},W.Run{W.BaseLocals{},W.Push{W.Flag{False{}},W.EmptyStack{}},state(room(),room(),xs)},W.Trap{}} : W.Flow}

def other_floor(xs):
  {==}

law other_block:
  for +xs: List<&2,List<&2,Nat>>
  {W.observe(step(W.Store32{0n},W.Append{W.NextFree{24n}},W.Append{W.Control{0n}},state(filled(True{},5n),filled(True{},5n),xs))) == S.Fault{} : S.Value}

def other_block(xs):
  {==}

# The length may only follow the cursor, and one row only the last.
law early_length:
  for +xs: List<&2,List<&2,Nat>>
  {step(W.Store32{4n},W.Append{W.Tail{0n,True{}}},W.Mutable{0n,0n,W.Unknown{}},state(filled(True{},5n),room(),xs)) == W.Fork{True{},W.Trap{},W.Trap{}} : W.Flow}

def early_length(xs):
  {==}

law first_element:
  for +xs: List<&2,List<&2,Nat>>
  {step(W.Store32{0n},W.Small{7n},free(0n),state(room(),room(),xs)) == W.Run{W.BaseLocals{},W.EmptyStack{},state(filled(True{},7n),room(),xs)} : W.Flow}

def first_element(xs):
  {==}

law second_element:
  for +xs: List<&2,List<&2,Nat>>
  {step(W.Store32{0n},W.Small{7n},free(0n),state(filled(True{},5n),room(),xs)) == W.Trap{} : W.Flow}

def second_element(xs):
  {==}
