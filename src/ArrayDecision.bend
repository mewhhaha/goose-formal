import Base
import ./Semantics.bend as S
import ./TypeRow.bend as R
import ./TypeSize.bend as Y
import ./UnsignedQuery.bend as U

# Both identifiers must address rows. Array elements additionally
# have to denote distinct types.
def reject(a: Bool, b: Bool, c: Bool, d: Bool, same: Bool) -> Bool:
  Bool.or(a,Bool.or(b,Bool.or(c,Bool.or(d,same))))

def permit(+n: Nat, +i: Nat, +j: Nat, same: Bool, body: Bool) -> Bool:
  bad = reject(R.negative(i),R.negative(j),R.past(i,n),R.past(j,n),same)
  Bool.pick(Bool,bad,False{},body)

def different(a: Bool, +b: Bool) -> Bool:
  Bool.pick(Bool,a,Bool.not(b),b)

# Equal-width structs and enums remain nominal. For integers both
# the declared bit count and the unsigned flag matter.
def compare(+a: Nat, b: Nat, sizes: Bool, distinct: Bool, counts: Bool, signs: Bool) -> Bool:
  Bool.or(Nat.is_ne(a,b),Bool.or(sizes,
    Bool.pick(Bool,Bool.or(Nat.is_eq(a,8n),Nat.is_eq(a,9n)),distinct,
      Bool.and(Nat.is_eq(a,3n),Bool.or(counts,signs)))))

def elements(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool) -> Bool:
  +x = S.row_at(xs,i)
  +y = S.row_at(xs,j)
  sizes = Nat.is_ne(Y.answer(xs,i,w),Y.answer(xs,j,w))
  counts = Nat.is_ne(S.cell(x,2n),S.cell(y,2n))
  signs = different(U.answer(xs,i),U.answer(xs,j))
  permit(S.rows(xs),i,j,Nat.is_eq(i,j),
    compare(S.cell(x,0n),S.cell(y,0n),sizes,Nat.is_ne(i,j),counts,signs))

# A slice paired with an array is disjoint. Only an array pair
# reaches the element comparison.
def forms(+a: Nat, +b: Nat, nested: Bool) -> Bool:
  Bool.or(Bool.and(Nat.is_eq(a,6n),Nat.is_eq(b,5n)),
    Bool.or(Bool.and(Nat.is_eq(a,5n),Nat.is_eq(b,6n)),
      Bool.and(Nat.is_eq(a,5n),Bool.and(Nat.is_eq(b,5n),nested))))

def answer(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, w: Bool) -> Bool:
  +x = S.row_at(xs,i)
  +y = S.row_at(xs,j)
  nested = elements(xs,S.cell(x,1n),S.cell(y,1n),w)
  permit(S.rows(xs),i,j,False{},forms(S.cell(x,0n),S.cell(y,0n),nested))
