import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Bits.bend as B
import ./Target.bend as Target

def Target.execution(xs,x,t,record,data0,header0,m):
  +xs = xs
  +x = x
  +t = t
  Equal.sym(S.Value,N.run(xs,N.empty(38n,t),[N.Write{10n,S.word(B.low(32n,x))}]),
    N.result(xs,N.typed(x,t)),
    N.step(xs,N.empty(38n,t),N.typed(x,t),10n,S.word(B.low(32n,x)),B.low(32n,x),Nil{},{==},{==}))
