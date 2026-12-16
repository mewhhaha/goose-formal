import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Bits.bend as B
import ./Target.bend as Target

def Target.execution(xs,t,x,record,data0,header0,m):
  +xs = xs
  +t = t
  +x = x
  Equal.sym(S.Value,N.run(xs,N.empty(17n,t),[N.Write{11n,S.word(B.low(32n,x))},N.Write{13n,S.word(1n)},N.Write{0n,S.word(t)}]),
    N.result(xs,N.variable(t,x,S.Scalar{1n},t)),
    N.set_variable(xs,t,x,S.word(B.low(32n,x)),{==}))
