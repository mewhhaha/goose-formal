import Base
import ./Safety.bend as Safety
import ./FrameChecks.bend as E

def Safety.calls(xs,ys,id,allowed):
  +xs = xs
  +ys = ys
  +id = id
  E.calls(xs,ys,id,E.entered(xs,ys,id,allowed))
