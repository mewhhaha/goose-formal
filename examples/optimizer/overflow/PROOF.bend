import Base
import ./Semantics.bend as S
import ./Edges.bend as E
import ./Overflow.bend as O
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Model.bend as Model

def reduces(+x: Nat, +y: Nat) ->
  {Model.run(x,y) == S.predicate(O.run(L.operation(),x,y)) : Maybe<&2,Bool>}:
  {==}

def L.representable(x,y):
  +x = x
  +y = y
  %O.correct(L.operation(),x,y) : {Model.run(x,y) == _ : Maybe<&2,Bool>}
  reduces(x,y)

def Safety.total(x,y):
  +x = x
  +y = y
  (S.test(L.operation(),63n,E.rank(63n,x),E.rank(63n,y)),L.representable(x,y))
