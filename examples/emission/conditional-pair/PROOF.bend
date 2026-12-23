import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.emit(xs,wide):
  match wide:
    case True{}: {==}
    case False{}: {==}

def Safety.total(xs,wide):
  +xs = xs
  +wide = wide
  (S.Buffer{xs,L.bytes(wide)},L.emit(xs,wide))
