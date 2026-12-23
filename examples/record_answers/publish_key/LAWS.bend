import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

# The answer and the symbol, ref and field stored when it is returned.
def pair(answer: Bool, symbol: S.Atom, ref: Bool, field: Nat) -> S.Value:
  S.Good{S.Pair{S.Bit{answer},S.Field{0n,symbol,S.Field{1n,S.Bit{ref},S.Field{2n,S.Word{field},S.EmptyRecord{}}}}}}

# A negative id clears only the symbol. A large id is stored before the
# test that rejects it. Neither touches the other two fields.
def result(negative: Bool, large: Bool, +ref: Bool, +field: Nat, +id: Nat, +flag: Bool) -> S.Value:
  +next : Nat = Bool.pick(Nat,flag,id,field)
  Bool.pick(S.Value,negative,pair(False{},S.Limit{True{},0n},ref,field),
    Bool.pick(S.Value,large,pair(False{},S.Word{id},ref,field),pair(Nat.is_eq(next,id),S.Word{id},flag,next)))

law publish:
  for +stop: Nat
  for +symbol: Nat
  for +ref: Bool
  for +field: Nat
  for +id: Nat
  for +flag: Bool
  {Model.run(stop,symbol,ref,field,id,flag) ==
   result(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,stop)),ref,field,id,flag) : S.Value}
