import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Target.bend as T

# Execute the actual prologue, including the wrap, global limit and
# page guards, up to and including the first write to global zero.
def allocate(ls: W.Locals, m: Nat, limit: Nat, budget: Nat) -> W.Flow:
  start : W.Flow = W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}
  F.path(W.limited_in(T.prefix(),start,m,limit,budget))

def admitted(+ls: W.Locals, m: Nat, limit: Nat) ->
  {allocate(ls,m,limit,W.allowance(T.code())) ==
    W.Run{W.SetAt{22n,W.Frame{3120n},W.SetAt{21n,W.Frame{0n},ls}},
          W.EmptyStack{},W.Copying{W.Saved{},3120n,W.Unknown{}}} : W.Flow}:
  {==}

def short(ls: W.Locals,m: Nat,limit: Nat) ->
  {allocate(ls,m,limit,3119n) == W.Trap{} : W.Flow}:
  {==}

def checked(+ls: W.Locals, m: Nat, budget: Nat) ->
  {W.step_with(W.FrameAdd{W.Groups{48n,24n}},W.Push{W.Frame{0n},W.EmptyStack{}},
               W.SetAt{21n,W.Frame{0n},ls},W.Plain{W.Saved{}},m,budget) ==
    W.Fork{Nat.is_le(3120n,budget),W.Run{W.SetAt{21n,W.Frame{0n},ls},
            W.Push{W.Frame{3120n},W.EmptyStack{}},W.Plain{W.Saved{}}},W.Trap{}} : W.Flow}:
  {==}

# Check malformed instruction terms independently of byte capture.
def add(size: W.Immediate,stack: W.Stack,ls: W.Locals) -> W.Flow:
  F.path(W.step_with(W.FrameAdd{size},stack,ls,W.Plain{W.Saved{}},0n,3120n))

def invalid(lo: Nat,hi: Nat) -> W.Flow:
  add(W.Groups{lo,hi},W.Push{W.Frame{0n},W.EmptyStack{}},W.SetAt{0n,W.Frame{0n},W.BaseLocals{}})

def low() -> {invalid(128n,2n) == W.Trap{} : W.Flow}: {==}
def small() -> {invalid(0n,1n) == W.Trap{} : W.Flow}: {==}
def unaligned() -> {invalid(1n,2n) == W.Trap{} : W.Flow}: {==}
def high() -> {W.frame_amount(W.Groups{0n,128n}) == 0n : Nat}: {==}

def no_tee() ->
  {add(W.Groups{48n,24n},W.Push{W.Frame{0n},W.EmptyStack{}},W.BaseLocals{}) == W.Trap{} : W.Flow}:
  {==}

def nonzero() ->
  {add(W.Groups{0n,2n},W.Push{W.Frame{8n},W.EmptyStack{}},W.SetAt{0n,W.Frame{8n},W.BaseLocals{}}) == W.Trap{} : W.Flow}:
  {==}

def ordinary(ls: W.Locals,budget: Nat) ->
  {W.step_with(W.Add32{},W.Push{W.Large{3120n},W.Push{W.Frame{0n},W.EmptyStack{}}},
               ls,W.Plain{W.Saved{}},0n,budget) == W.Trap{} : W.Flow}:
  {==}
