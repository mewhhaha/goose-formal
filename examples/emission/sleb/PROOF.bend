import Base
import ./Bits.bend as B
import ./Complement.bend as C
import ./Sleb.bend as T
import ./SignedWrite.bend as P
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.emit(xs,x):
  P.correct(xs,x)

def suffix(+xs: List<&2,Nat>, +x: Nat) ->
  {L.bytes(Model.run(xs,x)) == T.bytes(x) : List<&2,Nat>}:
  %L.emit(xs,x) : {L.bytes(Model.run(xs,x)) == L.bytes(_) : List<&2,Nat>}
  {==}

def L.read_back(xs,x):
  +x = x
  +xs = xs
  %Equal.sym(List<&2,Nat>,L.bytes(Model.run(xs,x)),T.bytes(x),suffix(xs,x)) :
    {T.read64(_) == Some{B.low(64n,x)} : Maybe<&2,Nat>}
  T.read_back(x)

def L.minimal(xs,x):
  +x = x
  +xs = xs
  +s = B.test(63n,x)
  %Equal.sym(List<&2,Nat>,L.bytes(Model.run(xs,x)),T.bytes(x),suffix(xs,x)) :
    T.Shortest(S.count(_),C.word(64n,s,x))
  T.minimal(10n,s,C.word(64n,s,x),T.capacity(x))

def L.capacity(xs,x):
  +x = x
  +xs = xs
  +s = B.test(63n,x)
  %Equal.sym(List<&2,Nat>,L.bytes(Model.run(xs,x)),T.bytes(x),suffix(xs,x)) :
    Z.Below(S.count(_),11n)
  T.size(10n,s,C.word(64n,s,x))

def Safety.total(xs,x):
  +x = x
  +xs = xs
  (S.Buffer{xs,T.bytes(x)},L.emit(xs,x))
