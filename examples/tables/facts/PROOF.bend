import Base
import ./Semantics.bend as S
import ./Query.bend as Q
import ./Model.bend as Model
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def Laws.classify(xs,id):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  +row = S.row_at(xs,id)
  +valid = K.valid(Z.high(63n,id),Z.high(63n,n),Nat.is_lt(id,n))
  %Laws.selected(row) : {Model.run(xs,id) == Some{Bool.and(valid,_)} : Maybe<&2,Bool>}
  K.flag_classification(Z.high(63n,id),Z.high(63n,n),id,n,Laws.field(S.row_at(xs,id)))

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (Laws.answer(xs,id),Laws.classify(xs,id))
