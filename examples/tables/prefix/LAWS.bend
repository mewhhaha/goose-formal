import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Owner.bend as O
import ./Model.bend as Model

# The static length prefix occupies the smallest of 1, 2, 4 and 8
# bytes that suffices. Counts use signed comparisons even for a
# malformed row with a negative count and a non-array type tag.
def size(byte: Bool, half: Bool, full: Bool) -> Nat:
  Bool.pick(Nat,byte,1n,Bool.pick(Nat,half,2n,Bool.pick(Nat,full,4n,8n)))

# Signed.open_threshold and Signed.closed_threshold show why
# fits is the signed comparison with a power or its predecessor.
def width(+x: Nat) -> Nat:
  size(Cmp.is_lt(Z.compare(x,256n)),Z.fits(16n,x),Z.fits(32n,x))

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Nat:
  +row = S.row_at(xs,id)
  existing = Bool.and(Nat.is_eq(S.cell(row,9n),2n),Bool.not(O.answer(True{},xs,id)))
  Bool.pick(Nat,existing,width(S.cell(row,2n)),0n)

# The first row access is unconditional. No static length field is
# present for an owner or any array kind other than A_LIMITED.
law prefix:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == S.within(Nat.is_lt(id,S.rows(xs)),S.word(answer(xs,id))) : S.Value}
