import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req



import ./NumericRange.bend as NR


# The two built-in integer banks start at type 2 (signed) and 6
# (unsigned). Search only four widths, preserving the original type
# when none match. Floating aliases and storage types take precedence.
def integer(+xs: List<&2,List<&2,Nat>>,id: Nat,+r: List<&2,Nat>) -> Nat:
  first = Bool.pick(Nat,Nat.is_ne(B.masked(64n,S.cell(r,5n),1n),0n),6n,2n)
  NR.find(4n,xs,id,S.cell(r,2n),first)

def alias(xs: List<&2,List<&2,Nat>>,+id: Nat,+r: List<&2,Nat>) -> Nat:
  Bool.pick(Nat,Nat.is_eq(S.cell(r,0n),4n),
    Bool.pick(Nat,Nat.is_eq(S.cell(r,2n),32n),10n,11n),
    Bool.pick(Nat,Nat.is_ne(S.cell(r,0n),3n),id,
      Bool.pick(Nat,Nat.is_eq(S.cell(r,10n),1n),5n,integer(xs,id,r))))

def result(+xs: List<&2,List<&2,Nat>>,+id: Nat) -> Nat:
  Bool.pick(Nat,Cmp.is_le(Z.compare(id,11n)),id,alias(xs,id,S.row_at(xs,id)))

law numeric:
  for +xs: List<&2,List<&2,Nat>>
  for +ty: Nat
  for ok: {G.eval(Req.entry(),C.inputs(xs,ty),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,ty) == S.word(result(xs,S.bits64(ty))) : S.Value}
