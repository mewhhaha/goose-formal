import Base
import ./LAWS.bend as L
import ./MarkRow.bend as K
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def L.written(ys,i,v,ok):
  +ys = ys
  +i = i
  +v = v
  +b = Nat.is_lt(i,S.rows(ys))
  +done : S.Value = S.Good{K.owner(S.replaced(ys,i,1n,v))}
  Equal.trans(S.Value,K.store(ys,i,v),S.within(b,done),done,K.written(ys,i,v),K.allowed(b,K.owner(S.replaced(ys,i,1n,v)),T.yes(S.bit(b),ok)))

def Safety.total(ys,i,v,ok):
  +ys = ys
  +i = i
  +v = v
  (K.owner(S.replaced(ys,i,1n,v)),L.written(ys,i,v,ok))

def Safety.satisfiable():
  ([[7n,2n]],(0n,(1n,{==})))
