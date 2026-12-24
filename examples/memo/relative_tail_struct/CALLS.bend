import Base
import ./Safety.bend as Safety
import ./TailCases.bend as E
import ./TailRoot.bend as P

def Safety.calls(xs,ys,id,allowed):
  +xs = xs
  +ys = ys
  +id = id
  P.calls(xs,ys,id,E.entered(xs,ys,id,allowed))
