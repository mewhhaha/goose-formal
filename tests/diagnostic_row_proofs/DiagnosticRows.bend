import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./Allocation.bend as A
import ./Target.bend as T
import ./DiagnosticCode.bend as Q

# Each of the three checked initializers has the same 65-store loop
# and copy instructions. The destinations and fill bases differ.
def before(prefix: W.Code,tail: W.Code) -> W.Code:
  J.emit(J.prefix(prefix),tail)

def region(clear: W.Code,tail: W.Code) -> W.Code:
  before(clear,W.Block{W.Loop{Q.initialize(),W.End{}},before(Q.snapshot(),tail)})

def stages() -> W.Code:
  region(Q.clear_a(),region(Q.clear_b(),region(Q.clear_c(),Q.phase())))

def split() ->
  {before(T.prefix(),before(Q.bases(),W.Block{before(Q.checks(),stages()),Q.restore()})) == T.code() : W.Code}:
  {==}

def run(code: W.Code,ls: W.Locals,st: W.State,m: Nat) -> W.Flow:
  F.path(W.limited_in(code,W.Run{ls,W.EmptyStack{},st},m,10n,3120n))

def start() -> W.State:
  W.Copying{W.Saved{},3120n,W.Unknown{}}

def live(rows: W.WordSpans) -> W.State:
  W.Copying{W.Saved{},3120n,W.ScratchWords{rows}}

def bases(ls: W.Locals) -> W.Locals:
  W.SetAt{25n,W.Frame{1040n},W.SetAt{24n,W.Frame{520n},W.SetAt{23n,W.Frame{0n},
    W.SetAt{22n,W.Saved{},W.SetAt{22n,W.Frame{3120n},W.SetAt{21n,W.Frame{0n},ls}}}}}}

def initialized(ls: W.Locals,rows: W.WordSpans) -> W.Flow:
  W.Run{ls,W.EmptyStack{},live(rows)}

def reached(+ls: W.Locals,+m: Nat) ->
  {F.path(W.limited_in(Q.bases(),A.allocate(ls,m,10n,W.allowance(T.code())),m,10n,3120n)) ==
   W.Run{bases(ls),W.EmptyStack{},start()} : W.Flow}:
  %Equal.sym(W.Flow,A.allocate(ls,m,10n,W.allowance(T.code())),
    W.Run{W.SetAt{22n,W.Frame{3120n},W.SetAt{21n,W.Frame{0n},ls}},W.EmptyStack{},start()},
    A.admitted(ls,m,10n)) :
    {F.path(W.limited_in(Q.bases(),_,m,10n,3120n)) == W.Run{bases(ls),W.EmptyStack{},start()} : W.Flow}
  {==}

def first_temp(a: W.WordWrites) -> W.WordSpans:
  W.WordSpan{1560n,520n,a,W.NoSpans{}}

def first(+a: W.WordWrites) -> W.WordSpans:
  W.WordSpan{0n,520n,a,first_temp(a)}

def second_temp(a: W.WordWrites,b: W.WordWrites) -> W.WordSpans:
  W.WordSpan{2080n,520n,b,first(a)}

def second(a: W.WordWrites,+b: W.WordWrites) -> W.WordSpans:
  W.WordSpan{520n,520n,b,second_temp(a,b)}

def third_temp(a: W.WordWrites,b: W.WordWrites,c: W.WordWrites) -> W.WordSpans:
  W.WordSpan{2600n,520n,c,second(a,b)}

def third(a: W.WordWrites,b: W.WordWrites,+c: W.WordWrites) -> W.WordSpans:
  W.WordSpan{1040n,520n,c,third_temp(a,b,c)}

def addresses(dst: Nat,temp: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{27n,W.Frame{temp},W.SetAt{26n,W.Frame{dst},ls}}

def seed(dst: Nat,temp: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{29n,W.Flag{False{}},W.SetAt{6n,W.Long{0n},W.SetAt{28n,W.Offset{65n},
    W.SetAt{6n,W.Long{65n},addresses(dst,temp,ls)}}}}

def clear_a(+ls: W.Locals,m: Nat) ->
  {run(Q.clear_a(),bases(ls),start(),m) ==
   initialized(seed(0n,1560n,bases(ls)),first_temp(W.AllZero{})) : W.Flow}: {==}

def clear_b(+ls: W.Locals,+a: W.WordWrites,m: Nat) ->
  {run(Q.clear_b(),bases(ls),live(first(a)),m) ==
   initialized(seed(520n,2080n,bases(ls)),second_temp(a,W.AllZero{})) : W.Flow}: {==}

def clear_c(+ls: W.Locals,+a: W.WordWrites,+b: W.WordWrites,m: Nat) ->
  {run(Q.clear_c(),bases(ls),live(second(a,b)),m) ==
   initialized(seed(1040n,2600n,bases(ls)),third_temp(a,b,W.AllZero{})) : W.Flow}: {==}

def copy_a(+ls: W.Locals,+a: W.WordWrites,m: Nat) ->
  {run(Q.snapshot(),addresses(0n,1560n,ls),live(first_temp(a)),m) ==
   initialized(addresses(0n,1560n,ls),first(a)) : W.Flow}: {==}

def copy_b(+ls: W.Locals,+a: W.WordWrites,+b: W.WordWrites,m: Nat) ->
  {run(Q.snapshot(),addresses(520n,2080n,ls),live(second_temp(a,b)),m) ==
   initialized(addresses(520n,2080n,ls),second(a,b)) : W.Flow}: {==}

def copy_c(+ls: W.Locals,+a: W.WordWrites,+b: W.WordWrites,+c: W.WordWrites,m: Nat) ->
  {run(Q.snapshot(),addresses(1040n,2600n,ls),live(third_temp(a,b,c)),m) ==
   initialized(addresses(1040n,2600n,ls),third(a,b,c)) : W.Flow}: {==}

def turn(ls: W.Locals,rows: W.WordSpans,m: Nat) -> W.Flow:
  F.path(W.iteration(Q.initialize(),ls,live(rows),m))

def stored(counter: Nat,at: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{29n,W.Offset{counter},W.SetAt{7n,W.Long{0n},W.SetAt{30n,W.Frame{at},ls}}}

def first_store(+ls: W.Locals,m: Nat) ->
  {turn(seed(0n,1560n,ls),first_temp(W.AllZero{}),m) ==
   W.Jump{0n,stored(1n,1560n,seed(0n,1560n,ls)),live(first_temp(W.WordAt{0n,0n,W.AllZero{}}))} : W.Flow}: {==}

def resumed(i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{29n,W.Offset{i},seed(0n,1560n,ls)}

def last_store(+ls: W.Locals,+cells: W.WordWrites,m: Nat) ->
  {turn(resumed(64n,ls),first_temp(cells),m) ==
   W.Jump{0n,stored(65n,2072n,resumed(64n,ls)),live(first_temp(W.WordAt{512n,0n,cells}))} : W.Flow}: {==}

def leaves(+ls: W.Locals,+rows: W.WordSpans,m: Nat) ->
  {turn(resumed(65n,ls),rows,m) == W.Jump{1n,resumed(65n,ls),live(rows)} : W.Flow}: {==}
