import Base
import ./Model.bend as Model
import ./Compiler.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B

def signed_bits(t: T.Primitive) -> Nat:
  match t:
    case T.Signed{1n+k}:
      k
    case _:
      63n

def magnitude(unsigned: Bool, n: Nat) -> Nat:
  Bool.pick(Nat, unsigned, 0n, B.shift(n, 1n))

def goal(unsigned: Bool, width: Nat) -> Nat:
  Bool.pick(Nat, unsigned, 0n, Z.weight(width))

def pattern(unsigned: Bool, n: Nat) -> S.Atom:
  Bool.pick(S.Atom, unsigned, S.Word{0n}, S.Limit{True{}, n})

def expected(+t: T.Primitive) -> S.Atom:
  pattern(T.unsigned(t), signed_bits(t))

law lower_bound:
  for i: Nat
  {Model.run(i) == S.Good{expected(T.primitive(i))} : S.Value}

# The bit pattern plus the absolute value of the lower bound is
# exactly the modulus for signed types. Both are zero for unsigned.
law complement:
  for +i: Nat
  {S.apply(~S.endpoint,
     S.word(magnitude(T.unsigned(T.primitive(i)), signed_bits(T.primitive(i)))),
     S.decoded(Model.run(i))) == S.word(goal(T.unsigned(T.primitive(i)), 64n)) : S.Value}
