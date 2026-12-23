import Base
import ./Bits.bend as B
import ./DecimalSigned.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def named(+xs: List<&2,Nat>,+v: Nat) -> S.Value:
  S.Good{S.Buffer{xs,103n <> 95n <> 116n <> S.signed_digits(v)}}

def L.emit(xs,x):
  +v = B.low(64n,x)
  %Equal.sym(S.Value,Model.callee0(S.buffer(xs),S.view([103n,95n,116n]),S.word64(x)),named(xs,v),
      D.named(xs,[103n,95n,116n],v,B.low_fits(64n,x))) : {S.chain(_,+w => w) == named(xs,v) : S.Value}
  {==}

def Safety.total(xs,x):
  +x = x
  +xs = xs
  (S.Buffer{xs,103n <> 95n <> 116n <> S.signed_digits(B.low(64n,x))},L.emit(xs,x))
