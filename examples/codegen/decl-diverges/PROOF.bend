import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Cursor32.bend as D
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./DeclSource.bend as P
import ./DeclSafety.bend as A
import ./DeclCalls.bend as K

def translation(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(xs,i) == S.predicate(G.eval(C.tree(),C.inputs(xs,i),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,i),S.Exact{}),P.start(xs,i),P.source(xs,i,S.Exact{})) :
    {Model.run(xs,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def L.search(xs,i):
  +xs = xs
  +i = i
  %P.agreement(xs,i) : {Model.run(xs,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,i,allowed):
  A.total(xs,i,allowed)

def Safety.satisfiable():
  A.witness(Z.weight(63n),D.high(63n))

def Safety.calls(xs,i,allowed):
  K.calls(xs,i)
