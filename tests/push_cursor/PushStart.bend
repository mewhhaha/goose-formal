import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./CodeSplit.bend as A
import ./PushStep.bend as P
import ./PushSource.bend as R
import ./PushGuard.bend as H
import ./PushAgreement.bend as Q

# The incoming body parameter is a signed i64. Only the first field of
# a block is narrowed to the signed i32 index in the outer loop.
def field(k: Nat) -> G.Expr:
  G.Column{G.Member{0n,4n},G.Pair{G.Name{2n},G.Integer{k}}}

def start(rest: G.Expr) -> G.Expr:
  +negative : G.Expr = G.Binary{S.SignedLt{},G.Name{2n},G.Integer{0n}}
  +wrong : G.Expr = G.Binary{S.Ne{},G.Widen32{field(2n)},G.Constant{0n,11n}}
  G.Block{G.If{G.Binary{S.Or{},negative,wrong},G.Return{G.Boundary{True{},0n}},
    G.Let{4n,field(4n),R.rebind(rest)}}}

def captured() -> {C.tree() == start(G.LimitedRows{0n,4n,R.body()}) : G.Expr}:
  {==}

# Size the walk first in an arbitrary environment. Both loops use the
# same node table, even though each helper has fresh parameter bindings.
def sized(+e: G.Env) ->
  {G.prepare(C.tree(),e) == start(G.expand(G.LimitedRows{0n,4n,R.body()},e)) : G.Expr}:
  {==}

def prepared(+xs: P.Rows(),+ts: P.Rows(),+ys: P.Rows(),+os: P.Rows(),+body: Nat,+node: Nat) ->
  {G.prepare(C.tree(),C.inputs(xs,ts,ys,os,body,node)) ==
   start(G.Expanded{G.descend(1n+S.rows(xs),0n,R.visit(xs))}) : G.Expr}:
  +e = C.inputs(xs,ts,ys,os,body,node)
  Equal.trans(G.Expr,G.prepare(C.tree(),e),start(G.expand(G.LimitedRows{0n,4n,R.body()},e)),
    start(G.Expanded{G.descend(1n+S.rows(xs),0n,R.visit(xs))}),sized(e),{==})

def read(xs: P.Rows(),i: Nat,k: Nat) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(k)))

def stop(xs: P.Rows(),+i: Nat,+mode: S.Policy) -> S.Value:
  S.binary(S.Or{},mode,S.binary(S.SignedLt{},mode,S.word(i),S.word(0n)),
    S.binary(S.Ne{},mode,S.widen32(read(xs,i,2n)),S.word(11n)))

def source(+xs: P.Rows(),+ts: P.Rows(),+ys: P.Rows(),+os: P.Rows(),+body: Nat,+node: Nat,+mode: S.Policy,+rest: G.Expr) ->
  {G.execute(start(rest),C.inputs(xs,ts,ys,os,body,node),mode) ==
   S.choose(stop(xs,S.bits64(body),mode),S.boundary(True{},0n),
     S.bind(read(xs,S.bits64(body),4n),+st => G.execute(R.rebind(rest),
       G.Bind{4n,st,C.inputs(xs,ts,ys,os,body,node)},mode))) : S.Value}:
  {==}

def block() -> W.Code:
  A.block(25n,T.code())

def entry() -> W.Code:
  A.take(41n,block(),W.End{})

# Check that the selected code really is the outer loop and that falling
# out of it sets the same sentinel result as the initial rejection.
def linked() ->
  {A.take(25n,T.code(),W.Block{A.take(41n,block(),
    W.Block{W.Loop{P.body(),W.End{}},W.Step{W.Boundary64{True{},0n},
      W.Step{W.Set{4n},W.Step{W.Br{0n},W.End{}}}}}),A.after(26n,T.code())}) == T.code() : W.Code}:
  {==}

def result(f: W.Flow) -> P.View:
  match f:
    case W.Fork{b,x,y}: Bool.pick(P.View,b,result(x),result(y))
    case W.Trap{}: P.Fault{}
    case W.Jump{0n,W.SetAt{4n,W.Limit{True{},0n},_},_}: P.Exhausted{}
    case W.Run{+ls,W.EmptyStack{},s}: P.More{W.get(ls,0n),W.get(ls,14n),s}
    case _: P.Bad{}

def exec(+h: P.ABI,xs: P.Rows(),ys: P.Rows(),i: Nat,ls: W.Locals,m: Nat) -> P.View:
  +regs : W.Locals = W.SetAt{2n,W.Long{i},W.SetAt{0n,P.owner(h,xs,ys),ls}}
  result(W.iteration(entry(),regs,P.state(h),m))

def answer(negative: Bool,+inside: Cmp,kind: Nat,ok: P.View) -> P.View:
  Bool.pick(P.View,negative,P.Exhausted{},H.valid(inside,
    Bool.pick(P.View,Bool.not(Nat.is_ne(S.link(True{},kind),11n)),H.valid(inside,ok),P.Exhausted{})))

def machine(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+i: Nat,+ls: W.Locals,+m: Nat) ->
  {exec(h,xs,ys,i,ls,m) ==
   answer(Cmp.is_lt(Z.compare(i,0n)),Nat.cmp(i,S.rows(xs)),S.cell(S.row_at(xs,i),2n),
    P.More{P.owner(h,xs,ys),W.Full32{S.cell(S.row_at(xs,i),4n)},P.state(h)}) : P.View}:
  {==}

def accepted(+test: Bool,+next: P.View) ->
  {Bool.pick(P.View,Bool.not(test),next,P.Exhausted{}) == Q.select(S.bit(test),P.Exhausted{},next) : P.View}:
  match test:
    case False{}: {==}
    case True{}: {==}

def compare(+negative: Bool,+inside: Cmp,+r: List<&2,Nat>,+p: W.Slot,+s: W.State,+mode: S.Policy) ->
  {answer(negative,inside,S.cell(r,2n),P.More{p,W.Full32{S.cell(r,4n)},s}) ==
   Q.select(S.binary(S.Or{},mode,S.bit(negative),S.binary(S.Ne{},mode,
      S.widen32(Q.read(Cmp.is_lt(inside),r,2n)),S.word(11n))),P.Exhausted{},
      Q.resume(Q.read(Cmp.is_lt(inside),r,4n),p,s)) : P.View}:
  match negative inside:
    case True{} _: {==}
    case False{} GT{}: {==}
    case False{} EQ{}: {==}
    case False{} LT{}: accepted(Nat.is_ne(S.link(True{},S.cell(r,2n)),11n),P.More{p,W.Full32{S.cell(r,4n)},s})

def first(+h: P.ABI,+xs: P.Rows(),+ys: P.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+mode: S.Policy) ->
  {exec(h,xs,ys,i,ls,m) ==
   Q.select(stop(xs,i,mode),P.Exhausted{},Q.resume(read(xs,i,4n),P.owner(h,xs,ys),P.state(h))) : P.View}:
  +p = P.owner(h,xs,ys)
  +r = S.row_at(xs,i)
  +negative = Cmp.is_lt(Z.compare(i,0n))
  +inside = Nat.cmp(i,S.rows(xs))
  Equal.trans(P.View,exec(h,xs,ys,i,ls,m),
    answer(negative,inside,S.cell(r,2n),P.More{p,W.Full32{S.cell(r,4n)},P.state(h)}),
    Q.select(stop(xs,i,mode),P.Exhausted{},Q.resume(read(xs,i,4n),p,P.state(h))),
    machine(h,xs,ys,i,ls,m),compare(negative,inside,r,p,P.state(h),mode))
