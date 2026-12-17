import Base
import ./Revision.bend as V
import ./Semantics.bend as S
import ./Safety.bend as Safety

def Safety.calls(xs,id,v,ok):
  +xs = xs
  +id = id
  +w = V.change(0n,xs,id,0n,v)
  +b = Nat.is_lt(id,S.rows(xs))
  %Equal.sym(S.Value,S.bit(b),S.bit(True{}),ok) :
    {V.before(False{},b,xs,id,0n,S.choose(_,w,S.Fault{})) == V.before(False{},b,xs,id,0n,w) : S.Value}
  {==}
