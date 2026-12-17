import Base
import ./PROOF.bend as P
import ./SelectedFlow.bend as F
import ./CacheFrame.bend as A
import ./CacheRound.bend as C
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W
import ./Goose.bend as G
import ./Capture.bend as Q
import ./CallPath.bend as H

def first(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+r: Nat,+m: Nat,+rest: W.Code) ->
  {F.path(W.exec(A.take(157n,A.body(Target.code()),rest),A.initial(a,b,c,d,r),m)) ==
   F.path(W.exec(rest,A.mid(a,b,c,d,r),m)) : W.Flow}:
  {==}

def end(f: W.Flow,m: Nat) -> S.Value:
  W.observe(W.exec(W.End{},W.leave(f),m))

def last() -> W.Code:
  A.after(157n,A.body(Target.code()))

def finish(+a: Nat,+b: Nat,+c: Nat,+d: Nat,r: Nat,+m: Nat) ->
  {end(W.exec(last(),A.mid(a,b,c,d,r),m),m) == S.Good{C.state(C.round(a,b,c,d),S.EmptyRecord{})} : S.Value}:
  {==}

def machine(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+r: Nat,+m: Nat) ->
  {W.run(Target.code(),Target.inputs(a,b,c,d,r),m) == S.Good{C.state(C.round(a,b,c,d),S.EmptyRecord{})} : S.Value}:
  +x = W.exec(A.take(157n,A.body(Target.code()),last()),A.initial(a,b,c,d,r),m)
  +y = W.exec(last(),A.mid(a,b,c,d,r),m)
  Equal.trans(S.Value,end(x,m),end(y,m),S.Good{C.state(C.round(a,b,c,d),S.EmptyRecord{})},
    H.result(W.End{},x,y,m,first(a,b,c,d,r,m,last())),finish(a,b,c,d,r,m))

def Target.execution(a,b,c,d,r,m):
  +a = a
  +b = b
  +c = c
  +d = d
  +r = r
  +m = m
  +out : S.Value = S.Good{C.state(C.round(a,b,c,d),S.EmptyRecord{})}
  +body = G.eval(Q.tree(),Q.inputs(a,b,c,d),S.Modulo{m})
  Equal.trans(S.Value,W.run(Target.code(),Target.inputs(a,b,c,d,r),m),out,body,
    machine(a,b,c,d,r,m),Equal.sym(S.Value,body,out,P.source(a,b,c,d,S.Modulo{m})))
