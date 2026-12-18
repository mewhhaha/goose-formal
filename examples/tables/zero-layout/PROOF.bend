import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./GuardedPath.bend as H
import ./ZeroLayoutSource.bend as N

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == S.predicate(G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}),N.entry(xs,ys,i),N.source(xs,ys,i,S.Exact{})) :
    {M.run(xs,ys,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def L.layout(xs,ys,i):
  +xs = xs
  +ys = ys
  +i = i
  %N.agreement(xs,ys,i) : {M.run(xs,ys,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}



def Safety.total(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  %Equal.sym(S.Value,N.entry(xs,ys,i),L.result(xs,ys,i),N.agreement(xs,ys,i)) : H.Total(False{},_)
  N.total(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),xs,S.row_at(ys,i),ok)

def Safety.satisfiable():
  ([],[[0n]],0n,{==})
