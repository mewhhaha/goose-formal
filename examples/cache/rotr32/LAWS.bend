import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

def rotate(+x: Nat, +n: Nat) -> Nat:
  k = B.low(5n,n)
  j = B.low(5n,S.difference(32n,32n,n))
  a = B.high(k,x)
  b = B.low(32n,B.shift(j,x))
  B.value(B.union(B.digits(32n,a),B.digits(32n,b)))

law result:
  for +x: Nat
  for +n: Nat
  {Model.run(x,n) == S.word(rotate(x,n)) : S.Value}
