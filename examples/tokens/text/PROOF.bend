import Base
import ./LAWS.bend as Laws
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def Laws.text(data,rows,i):
  +rows = rows
  +i = i
  T.branches(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(rows))),
    data,S.row_at(rows,i),Nat.is_lt(i,S.rows(rows)))

def Safety.total(data,rows,i,ok):
  +data = data
  +rows = rows
  +i = i
  +v = T.answer(data,rows,i)
  (v, %Equal.sym(S.Value,Model.run(data,rows,i),T.expected(data,rows,i),Laws.text(data,rows,i)) : {_ == S.Good{v} : S.Value}
      %Equal.sym(Bool,T.valid(data,rows,i),True{},T.safe(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(rows))),Nat.is_lt(i,S.rows(rows)),
        S.row_at(rows,i),S.count(data),ok)) : {S.within(_,S.Good{v}) == S.Good{v} : S.Value}
      {==})

# Exercise a nonempty interval at a nonzero offset.
def Safety.satisfiable():
  ([111n,107n],[[0n,1n,2n]],0n,{==})
