import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Tables.bend as T
import ./Target.bend as Target

def load(explicit: Bool, +order: Cmp, value: Nat) -> S.Value:
  +read = S.choose(S.bit(Cmp.is_lt(order)), S.word(value), S.Fault{})
  Bool.pick(S.Value, explicit, S.choose(S.bit(Cmp.is_ge(order)), S.Fault{}, read), read)

def branches(+negative: Bool, +past: Bool, +explicit: Bool, +order: Cmp, +value: Nat) ->
  {S.choose(S.bit(negative), S.word(0n), S.choose(S.bit(Bool.not(past)),
    load(explicit, order, value), S.word(0n))) ==
   S.choose(S.choose(S.bit(negative), S.bit(True{}), S.bit(past)), S.word(0n),
    S.within(Cmp.is_lt(order), S.word(value))) : S.Value}:
  match negative past explicit order:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} True{} LT{}:
      {==}
    case False{} False{} True{} EQ{}:
      {==}
    case False{} False{} True{} GT{}:
      {==}
    case False{} False{} False{} LT{}:
      {==}
    case False{} False{} False{} EQ{}:
      {==}
    case False{} False{} False{} GT{}:
      {==}

def Target.execution(xs, id, record, data, header, m):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  branches(Cmp.is_lt(Z.compare(id,0n)), Cmp.is_ge(Z.compare(id,n)), Nat.is_gt(T.checks(Target.code()),0n),
    Nat.cmp(id,n), S.cell(S.row_at(xs,id),0n))
