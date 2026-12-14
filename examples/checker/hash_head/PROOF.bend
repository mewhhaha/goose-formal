import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Bucket.bend as K
import ./BucketIndex.bend as I
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Bits.bend as B
import ./Signed.bend as Z
import ./SignedOrder.bend as O

def read(+rows: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  S.bind(v,+i => S.widen32(S.apply(~S.column, S.table(rows), S.apply(~S.pair,i,S.word(0n)))))

def load(+rows: List<&2,List<&2,Nat>>, +i: Nat, ok: Z.Below(i,S.rows(rows))) ->
  {read(rows,S.word(i)) == S.word(B.extend(31n,32n,S.cell(S.row_at(rows,i),0n))) : S.Value}:
  %Equal.sym(Cmp,Nat.cmp(i,S.rows(rows)),LT{},O.less(i,S.rows(rows),ok)) :
    {S.widen32(S.within(Cmp.is_lt(_),S.word(S.cell(S.row_at(rows,i),0n)))) ==
      S.word(B.extend(31n,32n,S.cell(S.row_at(rows,i),0n))) : S.Value}
  {==}

def found(+rows: List<&2,List<&2,Nat>>, +v: S.Value, +i: Nat, +n: Nat, size: {S.rows(rows) == n : Nat},
          proof: {v == S.word(i) : S.Value} & Z.Below(i,n)) ->
  {read(rows,v) == S.word(B.extend(31n,32n,S.cell(S.row_at(rows,i),0n))) : S.Value}:
  (result,below) = proof
  %Equal.sym(S.Value,v,S.word(i),result) :
    {read(rows,_) == S.word(B.extend(31n,32n,S.cell(S.row_at(rows,i),0n))) : S.Value}
  load(rows,i,%Equal.sym(Nat,S.rows(rows),n,size) : Z.Below(i,_) below)

# Keep the mask width symbolic until the final application. This lets
# I.index establish both the selected bucket and its bound before the
# checker has to evaluate any concrete 64-bit arithmetic.
def complete(+k: Nat, +rows: List<&2,List<&2,Nat>>, +n: Nat, +hash: Nat,
             size: {S.rows(rows) == n : Nat}, ok: L.valid(2n+k,n)) ->
  {S.choose(S.bit(Nat.is_eq(n,0n)),S.boundary(True{},0n),read(rows,I.finish(2n+k,hash,n))) ==
    S.Good{L.head(3n+k,rows,n,hash)} : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +t:
      +x = hash
      found(rows,I.finish(2n+k,x,1n+t),K.select(3n+k,x,t),1n+t,size,I.index(k,x,x,1n+t,{==},ok))

def L.lookup(rows,hash,ok):
  +rows = rows
  complete(61n,rows,S.rows(rows),S.bits64(hash),{==},ok)

def Safety.total(rows,hash,ok):
  +rows = rows
  +hash = hash
  (L.head(64n,rows,S.rows(rows),S.bits64(hash)),L.lookup(rows,hash,ok))

def Safety.satisfiable():
  (Nil{},(0n,{==}))
