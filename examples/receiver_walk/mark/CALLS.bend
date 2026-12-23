import Base
import ./MarkRow.bend as K
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def Safety.calls(ys,i,ok):
  +ys = ys
  +i = i
  +b = Nat.is_lt(i,S.rows(ys))
  K.checked(b,S.within(b,S.word(S.cell(S.row_at(ys,i),1n))),K.store(ys,i,1n),T.yes(S.bit(b),ok))
