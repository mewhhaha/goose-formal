import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def append(xs: List<&2,Nat>, byte: S.Value) -> S.Value:
  +out = S.apply(~S.push,S.buffer(xs),byte)
  S.seq(out,out)

def L.emit(xs,x):
  +xs = xs
  +x = x
  +out : S.Value = S.Good{S.Buffer{xs,[B.low(8n,x)]}}
  +v = S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,x,255n)})
  %Equal.sym(S.Value,v,S.word(B.low(8n,x)),M.masked_cast(8n,56n,x)) :
    {append(xs,_) == out : S.Value}
  {==}

def Safety.total(xs,x):
  +xs = xs
  +x = x
  (S.Buffer{xs,[B.low(8n,x)]},L.emit(xs,x))
