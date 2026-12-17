import Base
import ./PackedMemo.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def Safety.calls(xs,id,p,v,frozen,ok):
  match v:
    case True{}:
      +xs = xs
      +i = S.bits64(id)
      +q = S.bits64(p)
      +frozen = frozen
      P.call(True{},P.requires(xs,i,q,frozen),P.source(xs,i,q,3n,frozen,S.Exact{}),ok)
    case False{}:
      +xs = xs
      +i = S.bits64(id)
      +q = S.bits64(p)
      +frozen = frozen
      P.call(False{},P.requires(xs,i,q,frozen),P.source(xs,i,q,1n,frozen,S.Exact{}),ok)
