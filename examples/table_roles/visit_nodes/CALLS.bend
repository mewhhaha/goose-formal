import Base
import ./Safety.bend as Safety
import ./VisitCalls.bend as V

def Safety.calls(xs,ys,i,ok):
  V.agree(xs,ys,i,ok)
