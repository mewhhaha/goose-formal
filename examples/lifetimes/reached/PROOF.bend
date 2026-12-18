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
import ./ReachedSource.bend as N

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +slot: Bool) ->
  {M.run(xs,ys,i,slot) == G.eval(C.tree(),C.inputs(xs,ys,i,slot),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,i,slot),S.Exact{}),
    M.run(xs,ys,i,slot),N.source(xs,ys,i,slot,S.Exact{}))

def L.reached(xs,ys,i,slot):
  N.agreement(xs,ys,i,slot)

def Safety.total(xs,ys,i,slot,ok):
  +xs = xs
  +ys = ys
  +i = i
  +slot = slot
  +n : Nat = 1n+S.rows(xs)
  %Equal.sym(S.Value,M.run(xs,ys,i,slot),L.result(xs,ys,i,slot),N.agreement(xs,ys,i,slot)) : H.Total(True{},_)
  N.finite(n,xs,ys,i,slot,i,D.truth(U.valid(n,xs,ys,i),ok))

def example(w: (&i: Nat -> {S.bit(U.valid(1n,[],[],i)) == S.bit(True{}) : S.Value})) ->
  (&xs:List<&2,List<&2,Nat>> -> &ys:List<&2,List<&2,Nat>> -> &i:Nat -> &slot:Bool ->
    {G.eval(R.entry(),C.inputs(xs,ys,i,slot),S.Exact{}) == S.bit(True{}) : S.Value}):
  match w:
    case (i,ok): ([],[],i,False{},ok)

def Safety.satisfiable():
  example(U.empty())
