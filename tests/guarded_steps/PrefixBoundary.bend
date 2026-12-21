import Base
import ./CodeSplit.bend as A
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./SizeStores.bend as Store
import ./PrefixCode.bend as C

# Regression evidence for the current interpreter. Standard Wasm writes
# a flag pair. The current slot rules cannot execute the emitted shift.
def setter() -> W.Code:
  A.block(10n,C.store())

def tag(b: Bool) -> W.Slot:
  Bool.pick(W.Slot,b,W.Small{2n},W.Flag{True{}})

def selected(+b: Bool,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {F.path(W.exec(A.take(3n,setter(),W.End{}),R.start(W.SetAt{6n,W.Flag{b},ls},ys),m)) ==
   R.start(W.SetAt{4n,tag(b),W.SetAt{6n,W.Flag{b},ls}},ys) : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def shift() -> W.Code:
  A.take(3n,A.after(79n,A.block(3n,setter())),W.End{})

def emitted() ->
  {shift() == W.Step{W.Get{4n},W.Step{W.Small32{14n},W.Step{W.Shl32{},W.End{}}}} : W.Code}:
  {==}

def blocked(+b: Bool,+ls: W.Locals,+bits: List<&2,Bool>,+st: W.State,+m: Nat) ->
  {W.exec(shift(),W.Run{W.SetAt{4n,tag(b),ls},W.Push{W.Pattern{bits},W.EmptyStack{}},st},m) == W.Trap{} : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: {==}

def entry(p: W.Slot,i: Nat,b: Bool,ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Flag{b},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,ls}}}

def observed(+order: Cmp,+miss: Bool) -> L.View:
  Store.selected(order,miss,L.SizeStop{},L.SizeStop{})

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+ls: W.Locals,+m: Nat) ->
  {L.look(W.exec(C.store(),R.start(entry(R.owner(a,xs),i,b,ls),ys),m)) ==
   observed(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i))) : L.View}:
  match b:
    case True{}: {==}
    case False{}: {==}

def failure(+o: Cmp,+miss: Bool) ->
  {observed(o,miss) == L.SizeStop{} : L.View}:
  match o miss:
    case EQ{} _: {==}
    case GT{} _: {==}
    case LT{} True{}: {==}
    case LT{} False{}: {==}

def current(+d: Nat,+n: Nat,+depth: Nat,+visits: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+b: Bool,+ls: W.Locals,+m: Nat) ->
  {L.look(W.exec(A.take(11n,C.tail(d,n,depth,visits),W.End{}),R.start(entry(R.owner(a,xs),i,b,ls),ys),m)) ==
   L.SizeStop{} : L.View}:
  +order = Nat.cmp(i,S.rows(R.initial(a)))
  +miss = Nat.is_ne(M.tag(ys,i),B.low(32n,i))
  Equal.trans(L.View,L.look(W.exec(C.store(),R.start(entry(R.owner(a,xs),i,b,ls),ys),m)),observed(order,miss),L.SizeStop{},
    execute(a,xs,ys,i,b,ls,m),failure(order,miss))

# Observe the actual prepare path immediately before the three shift
# instructions. Include the complete successor table and masked bits.
def before() -> W.Code:
  inner = A.take(79n,A.block(3n,setter()),W.End{})
  outer = A.take(3n,setter(),W.Block{inner,W.End{}})
  A.take(10n,C.store(),W.Block{outer,W.End{}})

type View is Data:
  PrefixStopped{}
  PrefixInvalid{}
  PrefixPrepared{result: W.Slot,bits: List<&2,Bool>,state: W.State}

def view(f: W.Flow) -> View:
  match f:
    case W.Fork{b,x,y}: Bool.pick(View,b,view(x),view(y))
    case W.Run{ls,W.Push{W.Pattern{bits},W.EmptyStack{}},st}: PrefixPrepared{W.get(ls,4n),bits,st}
    case W.Trap{}: PrefixStopped{}
    case _: PrefixInvalid{}

def ready(+ys: List<&2,List<&2,Nat>>,i: Nat,b: Bool) -> View:
  keep = B.truncate(32n,B.expand(W.negative32([127n,127n],60n),32n))
  PrefixPrepared{tag(b),B.intersect(B.digits(32n,M.bits(ys,i)),keep),R.state(ys)}

def load(+order: Cmp,r: View) -> View:
  +in = Cmp.is_lt(order)
  Bool.pick(View,Cmp.is_ge(order),PrefixStopped{},Bool.pick(View,in,Bool.pick(View,in,r,PrefixStopped{}),PrefixStopped{}))

def guard(+order: Cmp,miss: Bool,hit: View,clear: View) -> View:
  +in = Cmp.is_lt(order)
  Bool.pick(View,Cmp.is_ge(order),PrefixStopped{},
    Bool.pick(View,in,Bool.pick(View,Bool.not(miss),load(order,hit),
      Bool.pick(View,in,Bool.pick(View,in,load(order,clear),PrefixStopped{}),PrefixStopped{})),PrefixStopped{}))

def prepare(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+ls: W.Locals,+m: Nat) ->
  {view(W.exec(before(),R.start(entry(R.owner(a,xs),i,b,ls),ys),m)) ==
    guard(Nat.cmp(i,S.rows(R.initial(a))),Nat.is_ne(M.tag(ys,i),B.low(32n,i)),
      ready(ys,i,b),ready(M.reset(ys,i,B.low(32n,i)),i,b)) : View}:
  match b:
    case True{}: {==}
    case False{}: {==}
