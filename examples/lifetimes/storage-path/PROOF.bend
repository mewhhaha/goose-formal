import Base
import ./Semantics.bend as S
import ./Cursor32.bend as D
import ./GuardedPath.bend as H
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./StoragePathSource.bend as N

def translation(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,i) == S.predicate(G.eval(C.tree(),C.inputs(xs,i),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,i),S.Exact{}),N.entry(xs,i),N.source(xs,i,S.Exact{})) :
    {M.run(xs,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def L.storage(xs,i):
  +xs = xs
  +i = i
  %N.agreement(xs,i) : {M.run(xs,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,i,ok):
  +xs = xs
  +i = i
  %Equal.sym(S.Value,N.entry(xs,i),L.result(xs,i),N.agreement(xs,i)) : H.Total(False{},_)
  N.finite(1n+S.rows(xs),xs,[],i,D.truth(S.acyclic(1n+S.rows(xs),xs,7n,True{},N.gate(),[],i),ok))

def Safety.satisfiable():
  ([[0n]],0n,{==})
