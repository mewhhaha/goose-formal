import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./TypeSize.bend as Y

def L.storage(xs,id,wide):
  Y.measured(xs,id,wide)

def Safety.total(xs,id,wide):
  +xs = xs
  +id = id
  +wide = wide
  (S.Word{Y.answer(xs,id,wide)},L.storage(xs,id,wide))
