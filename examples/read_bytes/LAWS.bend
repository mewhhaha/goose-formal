import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Slices.bend as V
import ./Bounds.bend as B
import ./Signed.bend as Z

# Exactly the requested view on success, the empty prefix on failure.
law borrow:
  for data: List<&2, Nat>
  for at: Nat
  for size: Nat
  {Model.run(data, at, size) == S.Good{V.expected(data, at, size)} : S.Value}

# Every permitted read from the returned view yields a real byte from
# the corresponding position in the original data.
law contents:
  for +data: List<&2, Nat>
  for +at: Nat
  for +size: Nat
  for +i: Nat
  for valid: B.Truth(V.fits(S.count(data), at, size))
  for inside: Z.Below(i, size)
  (&byte:Nat ->
    {S.fetch(data, Nat.add(at, i)) == S.word(byte) : S.Value}
    & {S.apply(~S.index, S.first(Model.run(data, at, size)), S.word(i)) == S.word(byte) : S.Value})
