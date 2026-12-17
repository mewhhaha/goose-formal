import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Requires.bend as R
import ./Cursor32.bend as D
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./InitSource.bend as P

def translation(+xs: List<&2,List<&2,Nat>>, +i: Nat, +key: Nat) ->
  {Model.run(xs,i,key) == G.eval(C.tree(),C.inputs(xs,i,key),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,i,key),S.Exact{}),Model.run(xs,i,key),
    P.source(xs,i,key,S.Exact{}))

def L.search(xs,i,key):
  P.agreement(xs,i,key)

def Safety.total(xs,i,key,allowed):
  P.total(xs,i,key,allowed)

def Safety.satisfiable():
  P.witness(Z.weight(31n),D.high(31n))
