import Base
import ./Semantics.bend as S
import ./QueryWrite.bend as D
import ./Safety.bend as Safety

def Safety.calls(xs,i,v,b,ok):
  +xs = xs
  +i = i
  +v = v
  +b = b
  D.calls(D.within(xs,i),D.put(xs,i,v),S.Bit{b},ok)
