import Base
import ./Bucket.bend as K
import ./Model.bend as Model
import ./ProbeResult.bend as D
import ./Probing.bend as J
import ./Semantics.bend as S
import ./Signed.bend as Z

# d is the number of skipped positions. All of them are occupied by
# different keys. Slot j is vacant or points to a row with this key.
def FirstSlot(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, v: S.Value) -> Type:
  &m:Nat -> &d:Nat -> &j:Nat ->
    {S.rows(xs) == 1n+m : Nat} & Z.Below(d,1n+m) & Z.Below(j,1n+m) &
    J.First(d,J.Index{xs,ys,id},m,K.select(64n,K.single(64n,32n,K.first(),id),m),j) &
    {v == S.word(j) : S.Value} & D.Every(xs,ys,id,d,j)

# The same witness describes all budgets under both arithmetic policies.
# A budget at most d produces a fault. Any greater budget returns j.
law first:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {S.bit(S.ready(xs,S.rows(ys))) == S.bit(True{}) : S.Value}
  FirstSlot(xs,ys,S.bits64(id),Model.run(xs,ys,id))
