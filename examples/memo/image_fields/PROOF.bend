import Base
import ./ImageRule.bend as Rule
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./ImageAgreement.bend as P
import ./ImageSource.bend as A
import ./ImageGraph.bend as D
import ./LAWS.bend as L
import ./Safety.bend as Safety

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.run(xs,ys,i) == S.predicate(G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{})) : Maybe<&2,Bool>}:
  P.translation(xs,ys,i)

def L.image(xs,ys,i):
  A.exact(xs,ys,i)

def L.succeeds(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  %Equal.sym(Maybe<&2,Bool>,M.run(xs,ys,i),Rule.result(xs,ys,i),L.image(xs,ys,i)) :
    (&b:Bool -> {_ == Some{b} : Maybe<&2,Bool>})
  D.answer(xs,ys,i,ok)

def Safety.total(xs,ys,i,ok):
  L.succeeds(xs,ys,i,ok)

def Safety.satisfiable():
  ([],[[3n]],0n,{==})
