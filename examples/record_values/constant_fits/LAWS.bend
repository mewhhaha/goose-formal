import Base
import ./Compiler.bend as T
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

# A constant is a 64-bit pattern and the type it was written with. Only
# u64 reads the pattern as an unsigned number.
def negative(+v: Nat, own: Nat) -> Bool:
  Bool.and(Bool.not(Nat.is_eq(own,9n)),Z.high(63n,v))

# At least -2^k and below 2^k.
def between(+k: Nat, below: Bool, +v: Nat) -> Bool:
  Bool.pick(Bool,below,S.lower_bound(k,v),Bool.not(Z.high(k,v)))

# Whether a type holds that number. A type that is not an integer gets
# the range of i64.
def holds(t: T.Primitive, +below: Bool, +v: Nat) -> Bool:
  match t:
    case T.Signed{1n+k}: between(k,below,v)
    case T.Unsigned{64n}: Bool.not(below)
    case T.Unsigned{n}: Bool.and(Bool.not(below),Bool.not(Z.high(n,v)))
    case _: between(63n,below,v)

law fits:
  for +v: Nat
  for +own: Nat
  for +ty: Nat
  {Model.run(v,own,ty) == Some{holds(T.primitive(ty),negative(v,own),v)} : Maybe<&2,Bool>}
