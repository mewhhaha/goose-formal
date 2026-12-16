import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S

def rotate(+x: Nat, +n: Nat) -> Nat:
  k = B.low(6n,n)
  j = B.low(6n,S.difference(64n,64n,n))
  a = B.low(64n,B.shift(k,x))
  b = B.high(j,x)
  B.value(B.union(B.digits(64n,a),B.digits(64n,b)))

law result:
  for +x: Nat
  for +n: Nat
  {Model.run(x,n) == S.word(rotate(x,n)) : S.Value}
