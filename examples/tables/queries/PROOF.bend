import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def threshold(+cut: Cmp, +actual: S.Value, +answer: Bool, ok: {actual == S.bit(answer) : S.Value}) ->
  {S.predicate(S.choose(S.bit(Cmp.is_lt(cut)),S.bit(False{}),actual)) ==
    Some{Bool.and(Cmp.is_ge(cut),answer)} : Maybe<&2,Bool>}:
  match cut:
    case LT{}:
      {==}
    case EQ{}:
      %Equal.sym(S.Value,actual,S.bit(answer),ok) :
        {S.predicate(_) == Some{answer} : Maybe<&2,Bool>}
      {==}
    case GT{}:
      %Equal.sym(S.Value,actual,S.bit(answer),ok) :
        {S.predicate(_) == Some{answer} : Maybe<&2,Bool>}
      {==}

def Laws.classify(data,id):
  +data = data
  +id = id
  +n = S.rows(data)
  +row = S.row_at(data,id)
  +rule = Laws.rule(row)
  +kind = S.cell(row,0n)
  +inside = Nat.is_lt(id,n)
  +neg = Z.high(63n,id)
  +huge = Z.high(63n,n)
  +value = K.lookup(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),inside,kind)
  threshold(Laws.threshold(id),K.eval(rule,value,inside,S.Exact{}),
    K.decision(neg,huge,inside,rule,kind),K.classify(neg,huge,id,n,kind,rule,{==}))

def Safety.total(data,id):
  +data = data
  +id = id
  (Laws.result(data,id),Laws.classify(data,id))
