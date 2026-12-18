import Base
import ./QueryGuards.bend as Q
import ./Safety.bend as Safety

def Safety.calls(xs,i,j,b,ok):
  Q.agree(xs,i,j,b)
