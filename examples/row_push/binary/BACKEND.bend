import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Bits.bend as B
import ./Target.bend as Target

def Target.execution(xs,op,l,r,t,record,data0,header0,m):
  +xs = xs
  +op = op
  +l = l
  +r = r
  +t = t
  Equal.sym(S.Value,N.run(xs,N.empty(19n,t),[N.Write{7n,S.word(B.low(32n,l))},N.Write{8n,S.word(B.low(32n,r))},N.Write{0n,S.word(op)}]),
    N.result(xs,N.binary(t,op,l,N.low(r))),
    N.set_binary(xs,op,l,r,t,S.word(B.low(32n,l)),S.word(B.low(32n,r)),{==},{==}))
