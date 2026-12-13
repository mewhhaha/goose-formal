import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Scalar.bend as U
import ./TypeQuery.bend as K
import ./LAWS.bend as L
import ./Safety.bend as Safety

def fallback(negative: Bool, past: Bool, inside: Bool, flag: Q.Test, p: S.Policy) -> S.Value:
  S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),S.bit(False{}),Q.source(flag,inside,p))

def checked(+order: Cmp, +flag: Q.Test, +p: S.Policy) ->
  {fallback(False{},Cmp.is_ge(order),Cmp.is_lt(order),flag,p) ==
    S.bit(Bool.and(Cmp.is_lt(order),Q.matches(flag))) : S.Value}:
  match order:
    case LT{}:
      Q.present_as(flag,p)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def safe(+neg: Bool, +huge: Bool, +id: Nat, +n: Nat, +flag: Q.Test, +p: S.Policy) ->
  {fallback(Cmp.is_lt(Z.order(neg,False{},id,0n)),Cmp.is_ge(Z.order(neg,huge,id,n)),
    Nat.is_lt(id,n),flag,p) == S.bit(Bool.and(K.valid(neg,huge,Nat.is_lt(id,n)),Q.matches(flag))) : S.Value}:
  match neg huge id:
    case True{} _ _:
      {==}
    case False{} True{} 0n:
      {==}
    case False{} True{} 1n+i:
      {==}
    case False{} False{} 0n:
      checked(Nat.cmp(0n,n),flag,p)
    case False{} False{} 1n+i:
      checked(Nat.cmp(1n+i,n),flag,p)

def select(a: S.Value, b: S.Value, flag: S.Value, p: S.Policy) -> S.Value:
  S.choose(S.binary(S.Or{},p,a,b),S.bit(True{}),flag)

def decision(+a: Bool, +b: Bool, +flag: Bool, p: S.Policy) ->
  {select(S.bit(a),S.bit(b),S.bit(flag),p) == S.bit(Bool.or(a,Bool.or(b,flag))) : S.Value}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def last(+xs: List<&2,List<&2,Nat>>, +id: Nat, p: S.Policy) -> S.Value:
  +n = S.rows(xs)
  fallback(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),Nat.is_lt(id,n),L.flag(xs,id),p)

def source(+xs: List<&2,List<&2,Nat>>, +id: Nat, +p: S.Policy) -> S.Value:
  select(U.source(xs,id,L.boolean(),p),U.source(xs,id,L.reference(),p),last(xs,id,p),p)

def exact(+xs: List<&2,List<&2,Nat>>, +id: Nat, +p: S.Policy) ->
  {source(xs,id,p) == S.bit(L.answer(xs,id)) : S.Value}:
  +n = S.rows(xs)
  +a = U.result(xs,id,L.boolean())
  +b = U.result(xs,id,L.reference())
  +out = S.bit(L.answer(xs,id))
  %Equal.sym(S.Value,U.source(xs,id,L.boolean(),p),S.bit(a),U.correct(xs,id,L.boolean(),p,{==})) :
    {select(_,U.source(xs,id,L.reference(),p),last(xs,id,p),p) == out : S.Value}
  %Equal.sym(S.Value,U.source(xs,id,L.reference(),p),S.bit(b),U.correct(xs,id,L.reference(),p,{==})) :
    {select(S.bit(a),_,last(xs,id,p),p) == out : S.Value}
  %Equal.sym(S.Value,last(xs,id,p),S.bit(L.marked(xs,id)),
    safe(Z.high(63n,id),Z.high(63n,n),id,n,L.flag(xs,id),p)) :
    {select(S.bit(a),S.bit(b),_,p) == out : S.Value}
  decision(a,b,L.marked(xs,id),p)

def L.unsigned(xs,id):
  +xs = xs
  +id = id
  %Equal.sym(S.Value,source(xs,id,S.Exact{}),S.bit(L.answer(xs,id)),exact(xs,id,S.Exact{})) :
    {S.predicate(_) == Some{L.answer(xs,id)} : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (L.answer(xs,id),L.unsigned(xs,id))
