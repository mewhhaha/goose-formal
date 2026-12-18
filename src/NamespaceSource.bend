import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./GuardedPath.bend as H
import ./WalkAgreement.bend as T
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as R
import ./LAWS.bend as L
import ./GuardedSource.bend as P

def source(+ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(ys,xs,i),p) == M.run(ys,xs,i) : S.Value}:
  T.translate(1n+S.rows(xs),C.inputs(ys,xs,i),S.word(i),p)

def test(+ys: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},v,S.word(0n)),
    S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.column,S.table(ys),S.apply(~S.pair,v,S.word(2n)))),S.word(2n)))

def state(n: Nat, ys: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, i: Nat, j: Nat) -> S.Value:
  L.cursor(n,C.inputs(ys,xs,i),S.word(j))

def link(n: Nat, +ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {state(n,ys,xs,i,j) == L.scan(n,ys,xs,j) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +r = D.value(xs,j,2n)
      +next = D.value(xs,j,6n)
      +hit = H.probe(ys,r,L.test(),L.tag())
      +inside = Nat.is_lt(j,S.rows(xs))
      %link(k,ys,xs,i,next) :
        {state(1n+k,ys,xs,i,j) == H.step(Cmp.is_lt(Z.compare(j,0n)),inside,hit,True{},j,_) : S.Value}
      P.step(Z.compare(j,0n),inside,r,next,True{},j,
        +v => test(ys,v),+v => L.cursor(k,C.inputs(ys,xs,i),v),hit,
        P.direct(Z.compare(r,0n),Nat.is_lt(r,S.rows(ys)),D.value(ys,r,2n),2n))

def agreement(+ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(ys,xs,i) == L.result(ys,xs,i) : S.Value}:
  link(1n+S.rows(xs),ys,xs,i,i)

def total(+ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat,
          ok: {G.eval(R.entry(),C.inputs(ys,xs,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  H.Total(True{},M.run(ys,xs,i)):
  +n : Nat = 1n+S.rows(xs)
  +valid = S.guarded(n,xs,6n,False{},2n,False{},ys,L.test(),i)
  %Equal.sym(S.Value,M.run(ys,xs,i),L.result(ys,xs,i),agreement(ys,xs,i)) : H.Total(True{},_)
  H.finite(n,xs,ys,i,6n,False{},2n,False{},L.test(),L.tag(),True{},D.truth(valid,ok))

def empty(+i: Nat, sign: {Z.high(63n,i) == True{} : Bool}) ->
  {G.eval(R.entry(),C.inputs([],[],i),S.Exact{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,Z.high(63n,i),True{},sign) :
    {S.bit(Bool.or(Cmp.is_lt(Z.order(_,False{},i,0n)),Bool.and(Nat.is_lt(i,0n),
      Bool.and(S.child_valid(L.test(),[],0n),False{})))) == S.bit(True{}) : S.Value}
  {==}
