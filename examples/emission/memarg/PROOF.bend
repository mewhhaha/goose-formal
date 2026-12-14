import Base
import ./LAWS.bend as L
import ./Memarg.bend as A
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.emit(xs,offset,wide):
  match wide:
    case True{}:
      A.correct(L.operation(True{}),xs,offset)
    case False{}:
      A.correct(L.operation(False{}),xs,offset)

def Safety.total(xs,offset,wide):
  +xs = xs
  +offset = offset
  +wide = wide
  (S.Buffer{xs,A.bytes(L.operation(wide),offset)},L.emit(xs,offset,wide))
