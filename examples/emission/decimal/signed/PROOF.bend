import Base
import ./Bits.bend as B
import ./DecimalSigned.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.emit(xs,x):
  +v = B.low(64n,x)
  D.integer(xs,Nil{},v,B.low_fits(64n,x))

def suffix(+xs: List<&2,Nat>, +x: Nat) ->
  {L.bytes(Model.run(xs,x)) == S.signed_digits(B.low(64n,x)) : List<&2,Nat>}:
  %L.emit(xs,x) : {L.bytes(Model.run(xs,x)) == L.bytes(_) : List<&2,Nat>}
  {==}

def L.reads(xs,x):
  +v = B.low(64n,x)
  %Equal.sym(List<&2,Nat>,L.bytes(Model.run(xs,x)),S.signed_digits(v),suffix(xs,x)) :
    D.Reads(64n,Z.high(63n,v),v,_)
  D.signed(v,B.low_fits(64n,x))

def Safety.total(xs,x):
  +x = x
  +xs = xs
  (S.Buffer{xs,S.signed_digits(B.low(64n,x))},L.emit(xs,x))
