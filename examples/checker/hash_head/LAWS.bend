import Base
import ./Bucket.bend as K
import ./BucketIndex.bend as I
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Bits.bend as B
import ./Signed.bend as Z

def valid(+k: Nat, +n: Nat) -> Type:
  {S.choose(S.bit(Nat.is_eq(n,0n)),S.bit(True{}),S.bit(Cmp.is_gt(Z.order(Z.high(k,n),False{},n,0n)))) == S.bit(True{}) : S.Value}

# The empty table returns -1. Otherwise use the low hash bits selected
# by length - 1, then sign-extend the stored i32 chain head.
def head(+width: Nat, +rows: List<&2,List<&2,Nat>>, +size: Nat, +hash: Nat) -> S.Atom:
  +index = K.select(width,hash,I.previous(size))
  Bool.pick(S.Atom,Nat.is_eq(size,0n),S.Limit{True{},0n},S.Word{B.extend(31n,32n,S.cell(S.row_at(rows,index),0n))})

law lookup:
  for +rows: List<&2,List<&2,Nat>>
  for +hash: Nat
  for ok: valid(63n,S.rows(rows))
  {Model.run(rows,hash) == S.Good{head(64n,rows,S.rows(rows),S.bits64(hash))} : S.Value}
