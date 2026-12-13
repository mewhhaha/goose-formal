import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def guarded(+order: Cmp, +kind: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(order)), S.word(0n), S.within(Cmp.is_lt(order), S.word(kind))) ==
    S.word(Bool.pick(Nat, Cmp.is_lt(order), kind, 0n)) : S.Value}:
  match order:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def safe(+neg: Bool, +huge: Bool, +id: Nat, +size: Nat, +kind: Nat) ->
  {S.choose(S.choose(S.bit(Cmp.is_lt(Z.order(neg, False{}, id, 0n))), S.bit(True{}),
             S.bit(Cmp.is_ge(Z.order(neg, huge, id, size)))),
    S.word(0n), S.within(Nat.is_lt(id,size), S.word(kind))) ==
    S.word(Bool.pick(Nat, Laws.eligible(neg,huge,Nat.is_lt(id,size)), kind, 0n)) : S.Value}:
  match neg huge id:
    case True{} _ _:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n+n:
      {==}
    case False{} False{} 0n:
      guarded(Nat.cmp(0n,size), kind)
    case False{} False{} 1n+n:
      guarded(Nat.cmp(1n+n,size), kind)

def Laws.type_kind(data, id):
  +data = data
  +id = id
  +size = S.rows(data)
  safe(Z.high(63n, id), Z.high(63n, size), id, size, S.cell(S.row_at(data,id),0n))

def Safety.total(data, id):
  +data = data
  +id = id
  (S.Word{Laws.kind(data,id)}, Laws.type_kind(data,id))
