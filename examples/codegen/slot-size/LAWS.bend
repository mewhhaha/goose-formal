import Base
import ./Lookup.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TypeRow.bend as R
import ./TypeSize.bend as Y

# A relative reference with length_storage zero has a ten-byte slot.
# Other types keep their ordinary size, including a missing type ID.
def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat, wide: Bool) -> Nat:
  relative = Bool.and(Nat.is_eq(D.field(xs,id,0n),7n),Nat.is_eq(D.field(xs,id,11n),0n))
  Bool.pick(Nat,Bool.and(R.available(xs,id),relative),10n,Y.answer(xs,id,wide))

law slot:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for +wide: Bool
  {Model.run(xs,id,wide) == S.word(answer(xs,id,wide)) : S.Value}
