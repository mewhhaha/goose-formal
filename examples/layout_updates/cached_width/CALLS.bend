import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./WidthCache.bend as C
import ./Safety.bend as Safety

def Safety.calls(xs,id,a,b,ok):
  C.checked(xs,id,a,b,ok)
