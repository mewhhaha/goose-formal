import Base
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./Target.bend as T
import ./SelectedFlow.bend as F

# The static reservation includes both branches of wa_load. The first
# direct wb_u call gets only the live top from the caller prologue.
def depths() -> {W.stack_frames(T.code()) == W.Depth{160n,32n} : W.Frames}:
  {==}

def middle() -> {W.stack_frames(T.callee1901()) == W.Depth{24n,8n} : W.Frames}:
  {==}

def inner() -> {W.stack_frames(T.callee2505()) == W.Depth{8n,0n} : W.Frames}:
  {==}

def local() -> {W.allowance(T.code()) == 160n : Nat}:
  {==}

def entry(+xs: List<&2,Nat>,mode: Bool,ptr: Nat) -> W.Flow:
  +ls = T.inputs(xs,mode,ptr)
  W.Run{ls,W.EmptyStack{},W.prepare(ls,W.initial(W.get(ls,0n)))}

def outer() -> W.Code:
  A.take(194n,T.code(),W.End{})

def body() -> W.Code:
  A.block(194n,T.code())

def first() -> W.Code:
  A.take(3n,body(),W.End{})

def selected() -> {first() == W.Step{W.Get{0n},W.Step{W.Const64{1n},
   W.Call{W.Groups{73n,19n},2n,T.callee2505(),W.End{}}}} : W.Code}:
  {==}

def header(xs: List<&2,Nat>,mode: Bool,ptr: Nat,budget: Nat) -> W.Flow:
  F.path(W.limited_in(outer(),entry(xs,mode,ptr),0n,10n,budget))

def direct(xs: List<&2,Nat>,mode: Bool,ptr: Nat,+budget: Nat) -> W.Flow:
  F.path(W.limited_in(first(),header(xs,mode,ptr,budget),0n,10n,budget))

def caller(f: W.Flow) -> W.Locals:
  match f:
    case W.Run{ls,_,_}: ls
    case _: W.BaseLocals{}

def live(ls: W.Locals,xs: List<&2,Nat>,out: List<&2,Nat>,+n: Nat) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Writing{W.Saved{},xs,out,n,n,353n,W.Area{160n,W.BaseLocals{},W.Unknown{}}}}

def prepared(+xs: List<&2,Nat>,+mode: Bool,+ptr: Nat) ->
  {header(xs,mode,ptr,192n) == live(caller(header(xs,mode,ptr,192n)),xs,Nil{},0n) : W.Flow}:
  {==}

def direct_reserved(+xs: List<&2,Nat>,+mode: Bool,+ptr: Nat) ->
  {direct(xs,mode,ptr,192n) == live(caller(header(xs,mode,ptr,192n)),xs,[1n],1n) : W.Flow}:
  {==}

def direct_fit(+xs: List<&2,Nat>,+mode: Bool,+ptr: Nat) ->
  {direct(xs,mode,ptr,168n) == live(caller(header(xs,mode,ptr,168n)),xs,[1n],1n) : W.Flow}:
  {==}

def direct_short(xs: List<&2,Nat>,mode: Bool,ptr: Nat) ->
  {direct(xs,mode,ptr,167n) == W.Trap{} : W.Flow}:
  {==}

# This is the first wa_load instruction in the actual caller. The
# preceding output and offset calculation are outside the projection.
def edge() -> W.Code:
  A.take(1n,A.after(93n,body()),W.End{})

def selected_load() ->
  {edge() == W.Call{W.Groups{109n,14n},2n,T.callee1901(),W.End{}} : W.Code}:
  {==}

# Separate helper control with an explicit offset and a live outer frame.
def supply(f: W.Flow,n: Nat) -> W.Flow:
  match f:
    case W.Run{+ls,W.EmptyStack{},st}:
      W.Run{ls,W.Push{W.Long{n},W.Push{W.get(ls,0n),W.EmptyStack{}}},st}
    case _: W.Trap{}

def load(mode: Bool,n: Nat,+budget: Nat) -> W.Flow:
  F.path(W.limited_in(edge(),supply(header([91n],mode,256n,budget),n),0n,10n,budget))

# The fixed writer supplies offsets below 128. This synthetic control
# alone takes wa_load's nested call while its 24-byte frame is live.
def loaded(+mode: Bool,+budget: Nat,bs: List<&2,Nat>,len: Nat) -> W.Flow:
  live(caller(header([91n],mode,256n,budget)),[91n],bs,len)

def synthetic_fit() ->
  {load(False{},128n,192n) == loaded(False{},192n,[40n,2n,128n,1n],4n) : W.Flow}:
  {==}

def synthetic_short() ->
  {load(False{},128n,191n) == W.Trap{} : W.Flow}:
  {==}

# The epilogue can restore the saved base in this post-call state.
# No assertion that the rest of the writer has executed.
def restore_outer(+xs: List<&2,Nat>,+mode: Bool,+ptr: Nat) ->
  {F.path(W.limited_in(A.after(195n,T.code()),direct(xs,mode,ptr,192n),0n,10n,192n)) ==
   W.Run{caller(header(xs,mode,ptr,192n)),W.EmptyStack{},
     W.Writing{W.Saved{},xs,[1n],1n,1n,353n,W.Area{0n,W.BaseLocals{},W.Unknown{}}}} : W.Flow}:
  {==}

def middle_short() ->
  {load(False{},12n,183n) == W.Trap{} : W.Flow}:
  {==}

# With a short immediate, wa_load uses its own two 3-byte scratch
# locations and never takes its wb_u arm. Inspect the complete state.
def small(+budget: Nat) -> W.Flow:
  +ds : List<&2,Nat> = [40n,2n,12n]
  mem = W.put_bytes(ds,165n,W.put_bytes(ds,175n,W.put_bytes([0n,0n,0n],175n,W.BaseLocals{})))
  ls = caller(header([91n],False{},256n,budget))
  W.Run{ls,W.EmptyStack{},W.Writing{W.Saved{},[91n],ds,3n,3n,353n,W.Area{160n,mem,W.Unknown{}}}}

def middle_fit() ->
  {load(False{},12n,184n) == small(184n) : W.Flow}:
  {==}

def middle_at_191() ->
  {load(False{},12n,191n) == small(191n) : W.Flow}:
  {==}

# wb_u has a private coordinate system. With a live outer and
# intermediate frame occupying [0,184), this leaves exactly eight
# usable bytes from the shared reservation.
def room(+top: Nat,budget: Nat) -> Nat:
  out : W.Slot = W.Output{256n,[91n],353n,W.Unknown{}}
  st : W.State = W.Writing{W.Saved{},[91n],[40n,2n],2n,2n,353n,W.Area{top,W.BaseLocals{},W.Unknown{}}}
  args : W.Stack = W.Push{W.Wide{128n},W.Push{out,W.EmptyStack{}}}
  W.unallocated(W.invoke(T.callee2505(),2n,args,st,W.BaseLocals{}),budget)

def boundary() ->
  {room(184n,192n) == 8n : Nat} & {room(184n,191n) == 7n : Nat}:
  ({==},{==})

def invalid_alias_restore(ls: W.Locals,st: W.State) ->
  {W.step_with(W.RestoreAliases{},W.Push{W.Flag{True{}},W.EmptyStack{}},ls,st,0n,192n) ==
   W.Trap{} : W.Flow}:
  {==}
