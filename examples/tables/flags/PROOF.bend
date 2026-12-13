import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Query.bend as Q
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def rule(nonnegative: Bool, below: Bool, field: Q.Test) -> Q.Test:
  Q.Both{Q.Both{Q.Given{nonnegative},Q.Given{below}},field}

def guarded(+order: Cmp, +field: Q.Test) ->
  {S.predicate(Q.source(rule(True{},Cmp.is_lt(order),field),Cmp.is_lt(order),S.Exact{})) ==
    Some{Bool.and(Cmp.is_lt(order),Q.matches(field))} : Maybe<&2,Bool>}:
  match order:
    case LT{}:
      Q.permitted(field,True{},{==})
    case EQ{}:
      {==}
    case GT{}:
      {==}

def exact(+neg: Bool, +huge: Bool, +id: Nat, +size: Nat, +field: Q.Test) ->
  {S.predicate(Q.source(rule(Cmp.is_ge(Z.order(neg,False{},id,0n)),
    Cmp.is_lt(Z.order(neg,huge,id,size)),field),Nat.is_lt(id,size),S.Exact{})) ==
    Some{Bool.and(K.valid(neg,huge,Nat.is_lt(id,size)),Q.matches(field))} : Maybe<&2,Bool>}:
  match neg huge id:
    case True{} _ _:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n+n:
      {==}
    case False{} False{} 0n:
      guarded(Nat.cmp(0n,size),field)
    case False{} False{} 1n+n:
      guarded(Nat.cmp(1n+n,size),field)

def Laws.classify(xs,id):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  exact(Z.high(63n,id),Z.high(63n,n),id,n,Laws.field(S.row_at(xs,id)))

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (Laws.answer(xs,id),Laws.classify(xs,id))
