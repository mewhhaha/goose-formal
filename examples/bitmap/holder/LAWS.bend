import Base
import ./Bits.bend as B
import ./Model.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z

# Bit zero is the low bit of the first u64. The word number is
# independent of the offset within that word.
def marked(word: Nat,offset: Nat) -> Bool:
  Nat.is_ne(B.masked(64n,word,B.low(64n,B.shift(offset,1n))),0n)

def member(+xs: List<&2,List<&2,Nat>>,+cell: Nat) -> Bool:
  +i = B.high(6n,cell)
  +n = S.rows(xs)
  Bool.and(Bool.not(Z.high(63n,n)),Bool.and(Nat.is_lt(i,n),
    marked(S.cell(S.row_at(xs,i),0n),B.low(6n,cell))))

law lookup:
  for +xs: List<&2,List<&2,Nat>>
  for +cell: Nat
  for allowed: {S.bit(Cmp.is_ge(Z.compare(cell,0n))) == S.bit(True{}) : S.Value}
  {M.run(xs,cell) == Some{member(xs,cell)} : Maybe<&2,Bool>}

law outside:
  for +xs: List<&2,List<&2,Nat>>
  for +cell: Nat
  for allowed: {S.bit(Cmp.is_ge(Z.compare(cell,0n))) == S.bit(True{}) : S.Value}
  for past: {Nat.is_lt(B.high(6n,cell),S.rows(xs)) == False{} : Bool}
  {M.run(xs,cell) == Some{False{}} : Maybe<&2,Bool>}
