import Base
import ./Semantics.bend as S
import ./Edges.bend as E
import ./Model.bend as Model

def operation() -> S.Math:
  S.Minus{}

# The mathematical result is representable precisely when its rank
# lies in [0, 2^64). There is no restriction on either argument.
law representable:
  for +x: Nat
  for +y: Nat
  {Model.run(x,y) == Some{S.test(operation(),63n,E.rank(63n,x),E.rank(63n,y))} : Maybe<&2,Bool>}
