import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Bits.bend as B
import ./Target.bend as Target

def Target.execution(xs,v,t,record,data0,header0,m):
  +xs = xs
  +v = v
  +t = t
  Equal.sym(S.Value,N.run(xs,N.empty(12n,t),[N.Write{0n,S.word(v)}]),
    N.result(xs,N.literal(12n,t,v)),
    N.step(xs,N.empty(12n,t),N.literal(12n,t,v),0n,S.word(v),v,Nil{},{==},{==}))
