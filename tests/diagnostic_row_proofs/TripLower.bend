import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Target.bend as T
import ./Helper.bend as H
import ./DiagnosticByte.bend as R
import ./DiagnosticFold.bend as D
import ./DiagnosticLower.bend as L
import ./Modular.bend as M

def folded(+x:Nat) -> Nat:
  B.low(8n,S.sum(32n,x,32n))

def select(+x:Nat,lo:Bool,hi:Bool) -> Nat:
  Bool.pick(Nat,lo,x,Bool.pick(Nat,hi,x,folded(x)))

def value(+x:Nat) -> Nat:
  select(x,Nat.is_lt(x,65n),Nat.is_gt(x,90n))

def choose(+x:Nat,+lo:Bool,+hi:Bool) ->
  {S.word(select(x,lo,hi)) ==
   S.choose(S.bit(lo),S.word(x),S.choose(S.bit(hi),S.word(x),S.word(folded(x)))) : S.Value}:
  match lo hi:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

# The result of each inline block agrees with the actual helper. Include
# its generated execution law as well as equality to its captured model.
def helper(+x:Nat,+m:Nat) ->
  {S.word(value(x)) == W.run(T.callee594(),H.inputs(x),m) : S.Value}:
  choose(x,Nat.is_lt(x,65n),Nat.is_gt(x,90n))

def complete(+x:Nat,+m:Nat) ->
  {M.fn89451(m,S.word(x)) == S.word(value(x)) : S.Value}:
  Equal.sym(S.Value,S.word(value(x)),L.folded(x,m),
    Equal.trans(S.Value,S.word(value(x)),W.run(T.callee594(),H.inputs(x),m),L.folded(x,m),
      helper(x,m),L.lower(x,m)))

def stack(s:R.Site,current:Nat) -> W.Stack:
  match s:
    case R.CurrentA{}: W.EmptyStack{}
    case R.PriorA{}: W.EmptyStack{}
    case R.CurrentB{}: W.EmptyStack{}
    case R.PriorB{}: W.Push{W.Small{current},W.EmptyStack{}}

def start(+s:R.Site,x:Nat,current:Nat,ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  W.Run{W.SetAt{R.register(s),W.Small{x},ls},stack(s,current),R.state(rows)}

def finish(+s:R.Site,x:Nat,current:Nat,ls:W.Locals,rows:W.WordSpans) -> W.Flow:
  W.Run{W.SetAt{D.dst(s),W.Small{x},ls},stack(s,current),R.state(rows)}

def lift(+s:R.Site,+x:Nat,+current:Nat,+ls:W.Locals,+rows:W.WordSpans,+lo:Bool,+hi:Bool) ->
  {Bool.pick(W.Flow,lo,finish(s,x,current,ls,rows),
      Bool.pick(W.Flow,hi,finish(s,x,current,ls,rows),finish(s,folded(x),current,ls,rows))) ==
   finish(s,select(x,lo,hi),current,ls,rows) : W.Flow}:
  match lo hi:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def run(+s:R.Site,x:Nat,current:Nat,ls:W.Locals,rows:W.WordSpans,m:Nat) -> W.Flow:
  F.path(W.looped_within(D.inline(s),start(s,x,current,ls,rows),m,3120n))

def locals(s:R.Site,x:Nat,ls:W.Locals) -> W.Locals:
  W.SetAt{R.register(s),W.Small{x},ls}

def inline(+s:R.Site,+x:Nat,+current:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat) ->
  {run(s,x,current,ls,rows,m) == finish(s,value(x),current,locals(s,x,ls),rows) : W.Flow}:
  match s:
    case R.CurrentA{}:
      lift(R.CurrentA{},x,current,locals(R.CurrentA{},x,ls),rows,Nat.is_lt(x,65n),Nat.is_gt(x,90n))
    case R.PriorA{}:
      lift(R.PriorA{},x,current,locals(R.PriorA{},x,ls),rows,Nat.is_lt(x,65n),Nat.is_gt(x,90n))
    case R.CurrentB{}:
      lift(R.CurrentB{},x,current,locals(R.CurrentB{},x,ls),rows,Nat.is_lt(x,65n),Nat.is_gt(x,90n))
    case R.PriorB{}:
      lift(R.PriorB{},x,current,locals(R.PriorB{},x,ls),rows,Nat.is_lt(x,65n),Nat.is_gt(x,90n))
