import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./CursorGroups.bend as Q
import ./Model.bend as M
import ./Leb.bend as E
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.write(xs,at,x,ok):
  Q.valid(False{},xs,at,x,ok)

def L.read_back(xs,at,x,ok):
  +xs = xs
  +at = at
  +x = x
  %Equal.sym(List<&2,Nat>,Q.emitted(at,M.run(xs,at,x)),Q.bytes(False{},x),Q.written(False{},xs,at,x,ok)) :
    {E.decode(_) == Some{B.low(64n,x)} : Maybe<&2,Nat>}
  E.roundtrip(10n,B.low(64n,x),E.word(x))

def Safety.satisfiable():
  ([0n,0n,0n,0n,0n,0n,0n,0n,0n,0n],0n,0n,{==})

def Safety.total(xs,at,x,ok):
  +xs = xs
  +at = at
  +x = x
  (Q.result(Q.bytes(False{},x),xs,at),L.write(xs,at,x,ok))
