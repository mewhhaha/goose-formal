import Base
import ./Semantics.bend as S
import ./EncodedScalar.bend as E
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def Laws.encoded_scalar(xs,id):
  +xs = xs
  +id = id
  %Equal.sym(S.Value,E.query(xs,id),S.bit(Laws.answer(xs,id)),E.correct(xs,id)) :
    {S.predicate(_) == Some{Laws.answer(xs,id)} : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (Laws.answer(xs,id),Laws.encoded_scalar(xs,id))
