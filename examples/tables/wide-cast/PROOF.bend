import Base
import ./Semantics.bend as S
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as R
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./GuardedPath.bend as H
import ./ChildWalk.bend as U
import ./WideCast.bend as K
import ./WideCastDecision.bend as Decision
import ./WideCastSource.bend as N

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}),
    M.run(xs,ys,i),N.source(xs,ys,i,S.Exact{}))

def L.unwrap(xs,ys,i):
  N.agreement(xs,ys,i)

def Safety.total(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  +n : Nat = 1n+S.rows(xs)
  %Equal.sym(S.Value,M.run(xs,ys,i),K.result(xs,ys,i),N.agreement(xs,ys,i)) : H.Total(True{},_)
  Decision.finite(n,xs,ys,i,D.truth(U.valid(n,xs,ys,i),ok))

def example(w: (&i: Nat -> {S.bit(U.valid(1n,[],[],i)) == S.bit(True{}) : S.Value})) ->
  (&xs:List<&2,List<&2,Nat>> -> &ys:List<&2,List<&2,Nat>> -> &i:Nat ->
    {G.eval(R.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}):
  match w:
    case (i,ok): ([],[],i,ok)

def Safety.satisfiable():
  example(U.empty())
