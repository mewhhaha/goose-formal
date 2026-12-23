import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SlotBits.bend as I

def L.hold(xs,last,ys,symbol,live,ok):
  +xs = xs
  +ys = ys
  +i = symbol
  I.closed(Z.compare(i,0n),Z.compare(i,S.rows(ys)),Nat.cmp(i,S.rows(ys)),live,xs,ys,i,ok)

def Safety.total(xs,last,ys,symbol,live,ok):
  +xs = xs
  +ys = ys
  +i = symbol
  +live = live
  (L.final(xs,ys,i,live),L.hold(xs,last,ys,i,live,ok))

def Safety.satisfiable():
  ([[0n]],(0n,([[1n]],(0n,(True{},{==})))))
