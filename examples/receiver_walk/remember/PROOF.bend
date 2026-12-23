import Base
import ./LAWS.bend as L
import ./MarkRow.bend as K
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def model(+ys: List<&2,List<&2,Nat>>, +i: Nat, b: Bool) ->
  {Model.run(ys,i,b) == S.within(Nat.is_lt(i,S.rows(ys)),S.Good{K.kept(ys,i,b)}) : S.Value}:
  match b:
    case True{}: K.keeps(ys,i,True{})
    case False{}: K.keeps(ys,i,False{})

def L.kept(ys,i,b,ok):
  +ys = ys
  +i = i
  +b = b
  +here = Nat.is_lt(i,S.rows(ys))
  +done : S.Value = S.Good{K.kept(ys,i,b)}
  Equal.trans(S.Value,Model.run(ys,i,b),S.within(here,done),done,model(ys,i,b),
    K.allowed(here,K.kept(ys,i,b),T.yes(S.bit(here),ok)))

def Safety.total(ys,i,b,ok):
  +ys = ys
  +i = i
  +b = b
  (K.kept(ys,i,b),L.kept(ys,i,b,ok))

def Safety.satisfiable():
  ([[7n,0n]],(0n,(True{},{==})))
