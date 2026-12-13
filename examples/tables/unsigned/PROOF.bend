import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Query.bend as Q
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Model.bend as Model

def grouped(+lo: Bool, +hi: Bool, +row: List<&2,Nat>, +inside: Bool) ->
  {Q.source(L.rule(lo,hi,row),inside,S.Exact{}) ==
   Q.source(K.flag_rule(lo,hi,Q.Both{L.integer(row),L.unsigned(row)}),inside,S.Exact{}) : S.Value}:
  match lo hi:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def L.classify(xs,id):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  +row = S.row_at(xs,id)
  +lo = Cmp.is_ge(Z.compare(id,0n))
  +hi = Cmp.is_lt(Z.compare(id,n))
  +field : Q.Test = Q.Both{L.integer(row),L.unsigned(row)}
  +inside = Nat.is_lt(id,n)
  %Equal.sym(S.Value,Q.source(L.rule(lo,hi,row),inside,S.Exact{}),
    Q.source(K.flag_rule(lo,hi,field),inside,S.Exact{}),grouped(lo,hi,row,inside)) :
    {S.predicate(_) == Some{L.answer(xs,id)} : Maybe<&2,Bool>}
  K.flag_classification(Z.high(63n,id),Z.high(63n,n),id,n,field)

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (L.answer(xs,id),L.classify(xs,id))
