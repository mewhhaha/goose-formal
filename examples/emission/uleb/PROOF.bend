import Base
import ./Bits.bend as B
import ./Leb.bend as D
import ./LebWrite.bend as P
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.emit(xs,x):
  P.correct(xs,x)

def suffix(+xs: List<&2,Nat>, +x: Nat) ->
  {L.bytes(Model.run(xs,x)) == D.encode(10n,B.low(64n,x)) : List<&2,Nat>}:
  %L.emit(xs,x) : {L.bytes(Model.run(xs,x)) == L.bytes(_) : List<&2,Nat>}
  {==}

def L.read_back(xs,x):
  +x = x
  +xs = xs
  %Equal.sym(List<&2,Nat>,L.bytes(Model.run(xs,x)),D.encode(10n,B.low(64n,x)),suffix(xs,x)) :
    {D.decode(_) == Some{B.low(64n,x)} : Maybe<&2,Nat>}
  D.roundtrip(10n,B.low(64n,x),D.word(x))

def L.minimal(xs,x):
  +x = x
  +xs = xs
  %Equal.sym(List<&2,Nat>,L.bytes(Model.run(xs,x)),D.encode(10n,B.low(64n,x)),suffix(xs,x)) :
    D.Shortest(S.count(_),B.low(64n,x))
  D.minimal(10n,B.low(64n,x),D.word(x))

def L.capacity(xs,x):
  +x = x
  +xs = xs
  %Equal.sym(List<&2,Nat>,L.bytes(Model.run(xs,x)),D.encode(10n,B.low(64n,x)),suffix(xs,x)) :
    Z.Below(S.count(_),11n)
  D.size(10n,B.low(64n,x))

def Safety.total(xs,x):
  +x = x
  +xs = xs
  (S.Buffer{xs,D.encode(10n,B.low(64n,x))},L.emit(xs,x))
