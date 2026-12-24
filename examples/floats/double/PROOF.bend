import Base
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.emit(xs,x):
  {==}

def Safety.total(xs,x):
  +xs = xs
  +x = x
  (S.Buffer{xs,68n <> S.byte_image(8n,x)},L.emit(xs,x))
