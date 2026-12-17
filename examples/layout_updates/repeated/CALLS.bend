import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./WidthCache.bend as C
import ./Safety.bend as Safety

def Safety.calls(xs,id,pad,a,b,ok):
  +ok = ok
  +pad = pad
  +xs = xs
  +id = id
  +a = a
  +b = b
  %Equal.sym(S.Value,C.repeated(True{},xs,id,pad,a,b),S.Good{C.expected(xs,id,pad,a,b)},
    C.twice(pad,True{},xs,id,a,b,ok)) : {_ == C.repeated(False{},xs,id,pad,a,b) : S.Value}
  Equal.sym(S.Value,C.repeated(False{},xs,id,pad,a,b),S.Good{C.expected(xs,id,pad,a,b)},
    C.twice(pad,False{},xs,id,a,b,ok))
