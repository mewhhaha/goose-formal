import Base
import ./ComponentCases.bend as E
import ./Safety.bend as Safety

def Safety.calls(xs,ys,id,allowed):
  +xs = xs
  +ys = ys
  +id = id
  E.calls(xs,ys,id,E.accepted(xs,ys,id,E.entered(xs,ys,id,allowed)))
