import Base
import ./LAWS.bend as L
import ./MarkRow.bend as K
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def L.marked(ys,i,ok):
  +ys = ys
  +i = i
  +b = Nat.is_lt(i,S.rows(ys))
  +done : S.Value = S.Good{K.answer(ys,i)}
  Equal.trans(S.Value,Model.run(ys,i),S.within(b,done),done,K.marked(ys,i,S.Exact{}),
    K.allowed(b,K.answer(ys,i),T.yes(S.bit(b),ok)))

def Safety.total(ys,i,ok):
  +ys = ys
  +i = i
  (K.answer(ys,i),L.marked(ys,i,ok))

def Safety.satisfiable():
  ([[7n,2n]],(0n,{==}))
