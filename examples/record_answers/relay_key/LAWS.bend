import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

def pair(answer: Bool, symbol: S.Atom, ref: Bool, field: Nat) -> S.Value:
  S.Good{S.Pair{S.Bit{answer},S.Field{0n,symbol,S.Field{1n,S.Bit{ref},S.Field{2n,S.Word{field},S.EmptyRecord{}}}}}}

# The callee starts from the updated record, so its early returns show
# the caller's store of zero instead of the field's value on entry.
def result(zero: Bool, negative: Bool, large: Bool, +symbol: Nat, +ref: Bool, +id: Nat) -> S.Value:
  Bool.pick(S.Value,zero,pair(False{},S.Word{symbol},ref,0n),
    Bool.pick(S.Value,negative,pair(False{},S.Limit{True{},0n},ref,0n),
      Bool.pick(S.Value,large,pair(False{},S.Word{id},ref,0n),pair(Nat.is_eq(id,id),S.Word{id},True{},id))))

law relay:
  for +stop: Nat
  for +symbol: Nat
  for +ref: Bool
  for +field: Nat
  for +id: Nat
  {Model.run(stop,symbol,ref,field,id) ==
   result(Nat.is_eq(id,0n),Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,stop)),symbol,ref,id) : S.Value}
