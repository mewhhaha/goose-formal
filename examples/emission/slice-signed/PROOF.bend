import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./CursorGroups.bend as Q
import ./Model.bend as M
import ./Sleb.bend as E
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.write(xs,at,x,ok):
  Q.valid(True{},xs,at,x,ok)

def L.read_back(xs,at,x,ok):
  +xs = xs
  +at = at
  +x = x
  %Equal.sym(List<&2,Nat>,Q.emitted(at,M.run(xs,at,x)),Q.bytes(True{},x),Q.written(True{},xs,at,x,ok)) :
    {E.read64(_) == Some{B.low(64n,x)} : Maybe<&2,Nat>}
  E.read_back(x)

def Safety.satisfiable():
  ([0n,0n,0n,0n,0n,0n,0n,0n,0n,0n],0n,0n,{==})

def Safety.total(xs,at,x,ok):
  +xs = xs
  +at = at
  +x = x
  (Q.result(Q.bytes(True{},x),xs,at),L.write(xs,at,x,ok))
