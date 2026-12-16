import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.grow_zero(xs,t):
  {==}

def Safety.total(xs,t):
  +xs = xs
  +t = t
  (L.result(xs,t),L.grow_zero(xs,t))
