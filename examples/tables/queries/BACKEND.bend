import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Tables.bend as T
import ./LAWS.bend as Laws
import ./Target.bend as Target

def guarded(+cut: Cmp, +actual: S.Value, +source: S.Value, ok: {actual == source : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(cut)),actual,S.bit(False{})) ==
    S.choose(S.bit(Cmp.is_lt(cut)),S.bit(False{}),source) : S.Value}:
  match cut:
    case LT{}:
      {==}
    case EQ{}:
      ok
    case GT{}:
      ok

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  +row = S.row_at(xs,id)
  +rule = Laws.rule(row)
  +kind = S.cell(row,0n)
  +negative = Cmp.is_lt(Z.compare(id,0n))
  +past = Cmp.is_ge(Z.compare(id,n))
  +order = Nat.cmp(id,n)
  +helper = T.helper_checks(Target.code())
  +checks = T.checks(Target.code())
  +source = K.lookup(negative,past,Cmp.is_lt(order),kind)
  +p : S.Policy = S.Modulo{m}
  guarded(Laws.threshold(id),K.run(negative,past,helper,order,checks,kind,rule),
    K.eval(rule,source,Cmp.is_lt(order),p),
    K.compiled(negative,past,helper,order,checks,kind,rule,p,{==}))
