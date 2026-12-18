import Base
import ./Semantics.bend as S
import ./QueryWrite.bend as D
import ./Safety.bend as Safety

def Safety.calls(xs,i,v,ok):
  +xs = xs
  +i = i
  +v = v
  D.calls(D.within(xs,i),D.put(xs,i,v),S.Word{v},ok)
