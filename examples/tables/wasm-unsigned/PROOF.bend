import Base
import ./Semantics.bend as S
import ./UnsignedQuery.bend as U
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.unsigned(xs,id):
  +xs = xs
  +id = id
  %Equal.sym(S.Value,U.source(xs,id,S.Exact{}),S.bit(U.answer(xs,id)),U.exact(xs,id,S.Exact{})) :
    {S.predicate(_) == Some{U.answer(xs,id)} : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (U.answer(xs,id),L.unsigned(xs,id))
