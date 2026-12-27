import Base
import ./SignedOrder.bend as O
import ./Bounds.bend as B
import ./Residue.bend as U
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./LoopFrames.bend as A
import ./Capture.bend as C
import ./Fragments.bend as T
import ./DiagnosticCode.bend as Q
import ./DiagnosticLower.bend as L
import ./DiagnosticCandidate.bend as P
import ./DiagnosticLoad.bend as R

# Each optimized load and each source call uses either the current
# position minus one, or the previous position minus one. For the fourth
# site, exclude the local.get of the pending first-string operand. Its
# preservation through the subsequent helper is proved by L.keeps.
type Site is Data:
  CurrentA{}
  PriorA{}
  CurrentB{}
  PriorB{}

def stride(s: Site) -> R.Row:
  match s:
    case CurrentA{}: R.Prev{}
    case PriorA{}: R.Prev2{}
    case CurrentB{}: R.Prev{}
    case PriorB{}: R.Prev2{}

def read(s: Site) -> W.Code:
  match s:
    case CurrentA{}: Q.select(Q.outer(),13n,17n)
    case PriorA{}: Q.select(Q.block(Q.outer(),39n),4n,17n)
    case CurrentB{}: Q.select(Q.inner(),0n,17n)
    case PriorB{}: Q.select(Q.transpose(),9n,17n)

def length(s: Site) -> Nat:
  match s:
    case CurrentA{}: 7n
    case PriorA{}: 7n
    case CurrentB{}: 8n
    case PriorB{}: 8n

def position(s: Site) -> Nat:
  match s:
    case CurrentA{}: 9n
    case PriorA{}: 9n
    case CurrentB{}: 13n
    case PriorB{}: 13n

def ptr(s: Site) -> Nat:
  match s:
    case CurrentA{}: 26n
    case PriorA{}: 26n
    case CurrentB{}: 27n
    case PriorB{}: 27n

def sub(s: Site) -> Nat:
  match s:
    case CurrentA{}: 11n
    case PriorA{}: 11n
    case CurrentB{}: 14n
    case PriorB{}: 14n

def register(s: Site) -> Nat:
  match s:
    case CurrentA{}: 28n
    case PriorA{}: 30n
    case CurrentB{}: 30n
    case PriorB{}: 31n

def args(+s: Site,j: Nat,p: Nat,+xs: List<&2,Nat>,ls: W.Locals) -> W.Locals:
  W.SetAt{position(s),W.Long{P.column(stride(s),j)},
    W.SetAt{length(s),W.Long{S.count(xs)},W.SetAt{ptr(s),W.Pointer{p,xs},ls}}}

def state(rows: W.WordSpans) -> W.State:
  W.Copying{W.Saved{},3120n,W.ScratchWords{rows}}

def done(+s: Site,+j: Nat,xs: List<&2,Nat>,ls: W.Locals,rows: W.WordSpans) -> W.Flow:
  W.Run{W.SetAt{register(s),W.Small{W.byte(xs,j)},W.SetAt{sub(s),W.Long{j},ls}},W.EmptyStack{},state(rows)}

def paths(s: Site,+j: Nat,+xs: List<&2,Nat>,ls: W.Locals,rows: W.WordSpans) -> W.Flow:
  +n = S.count(xs)
  Bool.pick(W.Flow,Nat.is_ge(j,n),W.Trap{},Bool.pick(W.Flow,Nat.is_lt(j,n),done(s,j,xs,ls,rows),W.Trap{}))

def run(+s: Site,j: Nat,p: Nat,xs: List<&2,Nat>,ls: W.Locals,rows: W.WordSpans,m: Nat) -> W.Flow:
  F.path(W.limited_in(read(s),W.Run{args(s,j,p,xs,ls),W.EmptyStack{},state(rows)},m,10n,3120n))

def physical(+s: Site,+j: Nat,+p: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+rows: W.WordSpans,m: Nat) ->
  {run(s,j,p,xs,ls,rows,m) == paths(s,P.slot(stride(s),j),xs,args(s,j,p,xs,ls),rows) : W.Flow}:
  match s:
    case CurrentA{}: {==}
    case PriorA{}: {==}
    case CurrentB{}: {==}
    case PriorB{}: {==}

def below(+j: Nat,+n: Nat,fit: {Nat.is_lt(j,n) == True{} : Bool}) ->
  {Nat.is_ge(j,n) == False{} : Bool}:
  ok = U.below(j,n,
    %Equal.sym(Bool,Nat.is_lt(j,n),True{},fit) : B.Truth(_)
    Unit{})
  %Equal.sym(Cmp,Nat.cmp(j,n),LT{},O.less(j,n,ok)) : {Cmp.is_ge(_) == False{} : Bool}
  {==}

def accessed(+s: Site,+j: Nat,+p: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+rows: W.WordSpans,+m: Nat,
             +fit: {Nat.is_lt(j,S.count(xs)) == True{} : Bool}) ->
  {run(s,j,p,xs,ls,rows,m) == done(s,j,xs,args(s,j,p,xs,ls),rows) : W.Flow}:
  +locals = args(s,j,p,xs,ls)
  +end = done(s,j,xs,locals,rows)
  +n = S.count(xs)
  +offset = P.slot(stride(s),j)
  %Equal.sym(W.Flow,run(s,j,p,xs,ls,rows,m),paths(s,offset,xs,locals,rows),physical(s,j,p,xs,ls,rows,m)) :
    {_ == end : W.Flow}
  %Equal.sym(Nat,offset,j,P.predecessor(stride(s),j)) : {paths(s,_,xs,locals,rows) == end : W.Flow}
  %Equal.sym(Bool,Nat.is_ge(j,n),False{},below(j,n,fit)) :
    {Bool.pick(W.Flow,_,W.Trap{},Bool.pick(W.Flow,Nat.is_lt(j,n),end,W.Trap{})) == end : W.Flow}
  %Equal.sym(Bool,Nat.is_lt(j,n),True{},fit) : {Bool.pick(W.Flow,_,end,W.Trap{}) == end : W.Flow}
  {==}

def expr(s: Site) -> G.Expr:
  match s:
    case CurrentA{}: T.ca()
    case PriorA{}: T.prior()
    case CurrentB{}: T.cb()
    case PriorB{}: T.older()

def env(s: Site,j: Nat,xs: List<&2,Nat>) -> G.Env:
  match s:
    case CurrentA{}: G.Bind{0n,S.view(xs),G.Bind{10n,S.word(1n+j),G.EmptyEnv{}}}
    case PriorA{}: G.Bind{0n,S.view(xs),G.Bind{10n,S.word(2n+j),G.EmptyEnv{}}}
    case CurrentB{}: G.Bind{1n,S.view(xs),G.Bind{14n,S.word(1n+j),G.EmptyEnv{}}}
    case PriorB{}: G.Bind{1n,S.view(xs),G.Bind{14n,S.word(2n+j),G.EmptyEnv{}}}

def call(x: S.Value,+scope: G.Env,+m: Nat) -> S.Value:
  S.stage(False{},x,+v => G.execute(C.tree(),G.Bind{0n,v,scope},S.Modulo{m}))

def byte(+j: Nat,+xs: List<&2,Nat>) -> S.Value:
  S.within(Nat.is_lt(j,S.count(xs)),S.fetch(xs,j))

def shape(+s: Site,+j: Nat,+xs: List<&2,Nat>,+m: Nat) ->
  {G.eval(expr(s),env(s,j,xs),S.Modulo{m}) ==
   call(byte(P.slot(stride(s),j),xs),env(s,j,xs),m) : S.Value}:
  match s:
    case CurrentA{}: {==}
    case PriorA{}: {==}
    case CurrentB{}: {==}
    case PriorB{}: {==}

def get(+j: Nat,+xs: List<&2,Nat>,+fit: {Nat.is_lt(j,S.count(xs)) == True{} : Bool}) ->
  {byte(j,xs) == S.word(W.byte(xs,j)) : S.Value}:
  +ok = Nat.is_lt(j,S.count(xs))
  +v = S.word(W.byte(xs,j))
  %A.fetched(xs,j) : {S.within(ok,_) == v : S.Value}
  %Equal.sym(Bool,ok,True{},fit) : {S.within(_,S.within(_,v)) == v : S.Value}
  {==}

def source(+s: Site,+j: Nat,+xs: List<&2,Nat>,+m: Nat,fit: {Nat.is_lt(j,S.count(xs)) == True{} : Bool}) ->
  {G.eval(expr(s),env(s,j,xs),S.Modulo{m}) == L.folded(W.byte(xs,j),m) : S.Value}:
  +scope = env(s,j,xs)
  +v = W.byte(xs,j)
  +answer = L.folded(v,m)
  +offset = P.slot(stride(s),j)
  %Equal.sym(S.Value,G.eval(expr(s),scope,S.Modulo{m}),call(byte(offset,xs),scope,m),shape(s,j,xs,m)) :
    {_ == answer : S.Value}
  %Equal.sym(Nat,offset,j,P.predecessor(stride(s),j)) : {call(byte(_,xs),scope,m) == answer : S.Value}
  %Equal.sym(S.Value,byte(j,xs),S.word(v),get(j,xs,fit)) : {call(_,scope,m) == answer : S.Value}
  {==}
