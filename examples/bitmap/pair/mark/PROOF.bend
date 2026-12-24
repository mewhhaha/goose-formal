import Base
import ./LAWS.bend as L
import ./PairWrites.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.mark(xs,ys,i,x,y,ok):
  +xs = xs
  +ys = ys
  +i = i
  +j = P.group(i)
  P.mark_result(xs,ys,i,j,x,y,P.both(Nat.is_lt(i,S.rows(xs)),Nat.is_lt(j,S.rows(ys)),ok),S.EmptyRecord{})

def Safety.total(xs,ys,i,x,y,ok):
  +xs = xs
  +ys = ys
  +i = i
  +x = x
  +y = y
  (P.owner(P.edited(P.Mark{},xs,i,x),P.edited(P.Mark{},ys,P.group(i),y),S.EmptyRecord{}),L.mark(xs,ys,i,x,y,ok))

def Safety.satisfiable():
  ([[3n]],([[1n]],(0n,(1n,(1n,{==})))))
