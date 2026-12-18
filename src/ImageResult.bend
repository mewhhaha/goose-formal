import Base
import ./ImageRule.bend as A
import ./SizeClass.bend as R
import ./Refine.bend as F
import ./Bounds.bend as B
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Q
import ./Token.bend as T
import ./ImageGraph.bend as D

def contract(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(D.allowed(xs,ys,i)) : S.Value}:
  {==}

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            ok: {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  B.Truth(D.allowed(xs,ys,i)):
  +b = D.allowed(xs,ys,i)
  +valid = T.enabled(True{},b,T.yes(S.bit(b),(%contract(xs,ys,i) : {_ == S.bit(True{}) : S.Value} ok)))
  %Equal.sym(Bool,b,True{},valid) : B.Truth(_)
  Unit{}

def answer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           ok: {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  (&b:Bool -> {A.result(xs,ys,i) == Some{b} : Maybe<&2,Bool>}):
  F.bit_result(A.result(xs,ys,i),D.total(A.plan(xs,ys),xs,ys,R.At{i},checked(xs,ys,i,ok)))
