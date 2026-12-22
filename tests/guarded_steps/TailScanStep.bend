import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Signed.bend as Z
import ./SizeReturn.bend as R
import ./TailScanCalls.bend as C
import ./TailScanPath.bend as P
import ./TailScanTarget.bend as Q

# Guards are ordered. The tail is excluded even when there is no
# addressable node at that index. Padding advances without either call.
type Route is Data:
  Finished{}
  Invalid{}
  Padding{}
  Check{}

def choose(negative: Bool,tail: Bool,order: Cmp,mask: Nat) -> Route:
  Bool.pick(Route,negative,Finished{},Bool.pick(Route,tail,Finished{},
    Bool.pick(Route,Cmp.is_lt(order),Bool.pick(Route,Nat.is_eq(mask,0n),Check{},Padding{}),Invalid{})))

def route(+c: C.Cursor,ys: List<&2,List<&2,Nat>>) -> Route:
  match c:
    case C.At{a,+xs,extra,+i,+j,ls}:
      +k = S.link(True{},j)
      choose(Cmp.is_lt(Z.compare32(j,0n)),Nat.is_eq(k,S.cell(S.row_at(ys,i),16n)),
        Nat.cmp(k,S.rows(xs)),B.single(19n,S.cell(S.row_at(xs,k),1n)))

def dispatch(r: Route,exit: W.Flow,skip: W.Flow,check: W.Flow) -> W.Flow:
  match r:
    case Finished{}: exit
    case Invalid{}: W.Trap{}
    case Padding{}: skip
    case Check{}: check

def guards(+negative: Bool,+tail: Bool,+order: Cmp,+mask: Nat,+exit: W.Flow,+skip: W.Flow,+check: W.Flow) ->
  {Bool.pick(W.Flow,negative,exit,Bool.pick(W.Flow,tail,exit,
    Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(order),
      Bool.pick(W.Flow,Nat.is_ne(mask,0n),skip,check),W.Trap{})))) ==
   dispatch(choose(negative,tail,order,mask),exit,skip,check) : W.Flow}:
  match negative tail order mask:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} GT{} _: {==}
    case False{} False{} EQ{} _: {==}
    case False{} False{} LT{} 0n: {==}
    case False{} False{} LT{} 1n+k: {==}

def execution(c: C.Cursor,fixed: W.Code,width: W.Code,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  F.path(W.iteration(Q.ops(fixed,width),C.start(c),R.state(ys),m))

def end(c: C.Cursor,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Jump{1n,C.start(c),R.state(ys)}

def advance(+c: C.Cursor,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  P.back(C.frame(c),C.row(c),ys)

def first(+c: C.Cursor,+fixed: W.Code,+width: W.Code,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  {execution(c,fixed,width,ys,m) ==
    dispatch(route(c,ys),end(c,ys),advance(c,ys),C.enter(c,fixed,width,ys,m)) : W.Flow}:
  match c:
    case C.At{+a,+xs,+extra,+i,+j,+ls}:
      +pos : C.Cursor = C.At{a,xs,extra,i,j,ls}
      +k = S.link(True{},j)
      +active = C.enter(pos,fixed,width,ys,m)
      +v = dispatch(route(pos,ys),end(pos,ys),advance(pos,ys),active)
      Equal.trans(W.Flow,execution(pos,fixed,width,ys,m),P.step(fixed,width,a,xs,ys,extra,i,j,ls,m),v,
        P.actual(fixed,width,a,xs,ys,extra,i,j,ls,m),
        guards(Cmp.is_lt(Z.compare32(j,0n)),Nat.is_eq(k,S.cell(S.row_at(ys,i),16n)),
          Nat.cmp(k,S.rows(xs)),B.single(19n,S.cell(S.row_at(xs,k),1n)),end(pos,ys),advance(pos,ys),active))

# Only the selected active path needs a call trace. Its evidence
# concerns the actual supplied bodies at the current iteration budget.
def Outcome(r: Route,+c: C.Cursor,+fixed: W.Code,+width: W.Code,+ys: List<&2,List<&2,Nat>>,+m: Nat,f: W.Flow) -> Type:
  match r:
    case Finished{}: {f == end(c,ys) : W.Flow}
    case Invalid{}: {f == W.Trap{} : W.Flow}
    case Padding{}: {f == advance(c,ys) : W.Flow}
    case Check{}: @+t: C.Trace -> @ok: C.Evidence(c,fixed,width,ys,m,t) -> {f == C.outcome(c,t) : W.Flow}

def apply(+r: Route,+c: C.Cursor,+fixed: W.Code,+width: W.Code,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  Outcome(r,c,fixed,width,ys,m,dispatch(r,end(c,ys),advance(c,ys),C.enter(c,fixed,width,ys,m))):
  match r:
    case Finished{}: {==}
    case Invalid{}: {==}
    case Padding{}: {==}
    case Check{}: +t => ok => C.execute(c,fixed,width,ys,m,t,ok)

def actual(+c: C.Cursor,+fixed: W.Code,+width: W.Code,+ys: List<&2,List<&2,Nat>>,+m: Nat) ->
  Outcome(route(c,ys),c,fixed,width,ys,m,execution(c,fixed,width,ys,m)):
  +r = route(c,ys)
  +v = dispatch(r,end(c,ys),advance(c,ys),C.enter(c,fixed,width,ys,m))
  %Equal.sym(W.Flow,execution(c,fixed,width,ys,m),v,first(c,fixed,width,ys,m)) :
    Outcome(r,c,fixed,width,ys,m,_)
  apply(r,c,fixed,width,ys,m)
