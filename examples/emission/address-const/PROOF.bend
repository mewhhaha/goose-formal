import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./SignedAddress.bend as A
import ./LAWS.bend as L
import ./Safety.bend as Safety

def same(+xs: List<&2,Nat>,+x: Nat,+wide: Bool) ->
  {M.run(xs,x,wide) == A.source(xs,x,wide) : S.Value}:
  {==}

def L.emit(xs,x,wide):
  +x = x
  +xs = xs
  +wide = wide
  Equal.trans(S.Value,M.run(xs,x,wide),A.source(xs,x,wide),
    S.Good{S.Buffer{xs,A.bytes(x,wide)}},same(xs,x,wide),A.emitted(xs,x,wide))

def Safety.total(xs,x,wide):
  +xs = xs
  +x = x
  +wide = wide
  (S.Buffer{xs,A.bytes(x,wide)},L.emit(xs,x,wide))
