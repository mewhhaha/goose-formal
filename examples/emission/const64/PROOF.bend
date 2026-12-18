import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./SignedConst.bend as K
import ./Sleb.bend as T
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Mask.bend as M

def L.emit(xs,x):
  K.emit64(xs,x)

def L.instruction(xs,x):
  +x = x
  +xs = xs
  %K.canonical64(x) :
    {Model.run(xs,B.low(64n,x)) == S.Good{S.Buffer{xs,66n <> _}} : S.Value}
  L.emit(xs,B.low(64n,x))

def L.read_back(xs,x):
  +x = x
  +xs = xs
  +v = B.low(64n,x)
  %Equal.sym(S.Value,Model.run(xs,B.low(64n,x)),S.Good{S.Buffer{xs,66n <> T.bytes(v)}},L.instruction(xs,x)) :
    {T.read64(L.immediate(_)) == Some{v} : Maybe<&2,Nat>}
  %M.retain(64n,0n,x) : {T.read64(T.bytes(v)) == Some{_} : Maybe<&2,Nat>}
  T.read_back(v)

def Safety.total(xs,x):
  +xs = xs
  +x = x
  (S.Buffer{xs,66n <> K.bytes(x)},L.emit(xs,x))
