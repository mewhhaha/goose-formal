import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Model.bend as Model
import ./SignedAddress.bend as A
import ./SignedConst.bend as K
import ./SignedWrite.bend as J
import ./LAWS.bend as L
import ./Safety.bend as Safety

def choice(+xs: List<&2,Nat>,wide: Bool,+x: Nat) -> S.Value:
  S.choose(S.bit(wide),K.source(xs,66n,x,J.small(x),J.digit(x)),K.branch32(xs,B.low(32n,x)))

def emitted(+xs: List<&2,Nat>,+wide: Bool,+x: Nat) ->
  {choice(xs,wide,x) == S.Good{S.Buffer{xs,A.bytes(x,wide)}} : S.Value}:
  match wide:
    case True{}: K.emit64(xs,x)
    case False{}: K.emit32(xs,x)

def same(+xs: List<&2,Nat>,+w: Nat,+x: Nat) ->
  {Model.run(xs,w,x) == choice(xs,Nat.is_eq(w,126n),x) : S.Value}:
  {==}

def L.emit(xs,w,x):
  +x = x
  +xs = xs
  +w = w
  +wide = Nat.is_eq(w,126n)
  Equal.trans(S.Value,Model.run(xs,w,x),choice(xs,wide,x),
    S.Good{S.Buffer{xs,A.bytes(x,wide)}},same(xs,w,x),emitted(xs,wide,x))

def Safety.total(xs,w,x):
  +x = x
  +xs = xs
  +w = w
  (S.Buffer{xs,A.bytes(x,Nat.is_eq(w,126n))},L.emit(xs,w,x))
