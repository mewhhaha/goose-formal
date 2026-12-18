import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./NamespaceSource.bend as N

def translation(+ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(ys,xs,i) == G.eval(C.tree(),C.inputs(ys,xs,i),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(ys,xs,i),S.Exact{}),M.run(ys,xs,i),N.source(ys,xs,i,S.Exact{}))

def L.search(ys,xs,i):
  N.agreement(ys,xs,i)

def Safety.total(ys,xs,i,ok):
  N.total(ys,xs,i,ok)

def Safety.satisfiable():
  ([],[],Z.weight(63n),N.empty(Z.weight(63n),D.high(63n)))
