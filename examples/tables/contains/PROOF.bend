import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Finite.bend as F
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def test(+v: S.Value, +p: S.Policy) -> S.Value:
  a = S.binary(S.Or{},p,S.binary(S.Eq{},p,v,S.word(5n)),S.binary(S.Eq{},p,v,S.word(6n)))
  b = S.binary(S.Or{},p,a,S.binary(S.Eq{},p,v,S.word(8n)))
  c = S.binary(S.Or{},p,b,S.binary(S.Eq{},p,v,S.word(7n)))
  S.binary(S.Or{},p,c,S.binary(S.Eq{},p,v,S.word(9n)))

def read(inside: Bool, kind: Nat, p: S.Policy) -> S.Value:
  S.bind(S.within(inside,S.word(kind)), +v => test(v,p))

def checked(+order: Cmp, +kind: Nat) ->
  {S.predicate(S.choose(S.bit(Cmp.is_ge(order)), S.bit(True{}),
    read(Cmp.is_lt(order),kind,S.Exact{}))) ==
    Some{Bool.or(Bool.not(Cmp.is_lt(order)),Laws.possible(kind))} : Maybe<&2,Bool>}:
  match order:
    case LT{}:
      F.prove(~(+v => S.predicate(test(S.word(v),S.Exact{}))), ~Laws.possible,
        10n, 0n, kind, tail => {==})
    case EQ{}:
      {==}
    case GT{}:
      {==}

def safe(+neg: Bool, +huge: Bool, +id: Nat, +size: Nat, +kind: Nat) ->
  {S.predicate(S.choose(S.choose(S.bit(Cmp.is_lt(Z.order(neg, False{}, id, 0n))), S.bit(True{}),
             S.bit(Cmp.is_ge(Z.order(neg, huge, id, size)))),
    S.bit(True{}), read(Nat.is_lt(id,size),kind,S.Exact{}))) ==
    Some{Laws.expected(neg,huge,Nat.is_lt(id,size),kind)} : Maybe<&2,Bool>}:
  match neg huge id:
    case True{} _ _:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n+n:
      {==}
    case False{} False{} 0n:
      checked(Nat.cmp(0n,size),kind)
    case False{} False{} 1n+n:
      checked(Nat.cmp(1n+n,size),kind)

def Laws.may_contain_array(xs,id):
  +xs = xs
  +id = id
  +size = S.rows(xs)
  safe(Z.high(63n,id),Z.high(63n,size),id,size,S.cell(S.row_at(xs,id),0n))

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (Laws.answer(xs,id), Laws.may_contain_array(xs,id))
