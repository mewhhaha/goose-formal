import Base
import ./SizeReturn.bend as Y
import ./Wasm.bend as W
import ./ImageRule.bend as D
import ./ImageCode.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as R
import ./ImageFrame.bend as H
import ./ImageHead.bend as V
import ./ImageArray.bend as U
import ./Bits.bend as B

def gate(+ys: List<&2,List<&2,Nat>>,+tag: Bool,clear: Bool,+rest: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Bool.not(tag),rest,Bool.pick(W.Flow,clear,rest,H.end(ys,Some{True{}})))

def leaf(+ys: List<&2,List<&2,Nat>>,t: Bool,b: Bool,rest: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Bool.not(t),rest,H.end(ys,Some{b}))

def outer(+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,array: W.Flow) -> W.Flow:
  +k = S.cell(row,0n)
  gate(ys,Nat.is_eq(k,9n),Nat.is_eq(B.single(31n,S.cell(row,5n)),0n),
    leaf(ys,Nat.is_eq(k,3n),Nat.is_ne(S.cell(row,10n),0n),
      leaf(ys,Nat.is_eq(k,7n),Nat.is_eq(S.cell(row,11n),0n),array)))

def check(+bound: Cmp,inside: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(bound),inside,W.Trap{}))

def run(+ys: List<&2,List<&2,Nat>>,child: W.Code,loop: W.Code,p: W.Slot,i: Nat,top: Bool,base: W.Locals,m: Nat) -> W.Flow:
  H.finish(W.exec(C.whole(child,loop),H.start(ys,H.params(top,p,i,base)),m))

def load(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         +top: Bool,+base: W.Locals,+m: Nat,+child: W.Code,+loop: W.Code) ->
  {run(ys,child,loop,H.owner(a,xs,ys),i,top,base,m) ==
   check(Nat.cmp(i,S.rows(H.table(a,ys))),outer(ys,S.row_at(ys,i),U.run(ys,child,loop,V.row(ys,H.owner(a,xs,ys),i,top,base),m))) : W.Flow}:
  match top:
    case True{}: {==}
    case False{}: {==}

def variable(+ys: List<&2,List<&2,Nat>>,+tag: Bool,+clear: Bool,+rest: W.Flow,+r: Maybe<&2,Bool>,ok: {rest == H.end(ys,r) : W.Flow}) ->
  {gate(ys,tag,clear,rest) == H.end(ys,D.pick(Bool.and(tag,Bool.not(clear)),Some{True{}},r)) : W.Flow}:
  match tag clear:
    case True{} True{}: ok
    case True{} False{}: {==}
    case False{} _: ok

def take(+ys: List<&2,List<&2,Nat>>,+tag: Bool,+b: Bool,+rest: W.Flow,+r: Maybe<&2,Bool>,ok: {rest == H.end(ys,r) : W.Flow}) ->
  {leaf(ys,tag,b,rest) == H.end(ys,D.pick(tag,Some{b},r)) : W.Flow}:
  match tag:
    case True{}: {==}
    case False{}: ok

def choose(+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+trial: W.Flow,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
           ok: {trial == H.end(ys,U.rule(row,x,y)) : W.Flow}) ->
  {outer(ys,row,trial) == H.end(ys,D.decide(row,x,y)) : W.Flow}:
  +k = S.cell(row,0n)
  +a = Nat.is_eq(k,3n)
  +b = Nat.is_eq(k,7n)
  +int = Nat.is_ne(S.cell(row,10n),0n)
  +ref = Nat.is_eq(S.cell(row,11n),0n)
  +v = U.rule(row,x,y)
  +next = D.pick(b,Some{ref},v)
  +read = leaf(ys,b,ref,trial)
  variable(ys,Nat.is_eq(k,9n),Nat.is_eq(B.single(31n,S.cell(row,5n)),0n),
    leaf(ys,a,int,read),D.pick(a,Some{int},next),take(ys,a,int,read,next,take(ys,b,ref,trial,v,ok)))

def bound(+ys: List<&2,List<&2,Nat>>,+order: Cmp,+v: W.Flow,+r: Maybe<&2,Bool>,ok: {v == H.end(ys,r) : W.Flow}) ->
  {check(order,v) == H.end(ys,D.pick(Cmp.is_lt(order),r,None{})) : W.Flow}:
  match order:
    case GT{}: {==}
    case EQ{}: {==}
    case LT{}: ok

def simulate(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,
             +length: {S.rows(ys) == S.rows(H.table(a,ys)) : Nat},
             +s: S.Schedule,+t: S.Schedule,child: H.Query(s,a,xs,ys,m),fields: H.Loop(t,a,xs,ys,m)) ->
  H.Query(S.Query{S.Visit{s,t}},a,xs,ys,m):
  +i => +top => +base =>
    +p = H.owner(a,xs,ys)
    +row = S.row_at(ys,i)
    +c = C.code(s)
    +loop = C.code(t)
    +x = D.run(s,xs,ys,R.At{S.cell(row,1n)})
    +y = D.run(t,xs,ys,D.head(xs,row))
    +order = Nat.cmp(i,S.rows(ys))
    +trial = U.run(ys,c,loop,V.row(ys,p,i,top,base),m)
    +r = D.decide(row,x,y)
    %Equal.sym(W.Flow,run(ys,c,loop,p,i,top,base,m),check(Nat.cmp(i,S.rows(H.table(a,ys))),outer(ys,row,trial)),load(a,xs,ys,i,top,base,m,c,loop)) :
      {_ == H.end(ys,D.pick(Cmp.is_lt(order),r,None{})) : W.Flow}
    %length :
      {check(Nat.cmp(i,_),outer(ys,row,trial)) == H.end(ys,D.pick(Cmp.is_lt(order),r,None{})) : W.Flow}
    bound(ys,order,outer(ys,row,trial),r,choose(ys,row,trial,x,y,U.simulate(a,xs,ys,i,top,base,m,s,t,child,fields)))
