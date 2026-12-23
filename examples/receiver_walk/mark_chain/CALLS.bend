import Base
import ./MarkChainSource.bend as P
import ./Safety.bend as Safety

def Safety.calls(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  P.calls(xs,ys,i)
