import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Scalar.bend as U
import ./Query.bend as Q
import ./TypeQuery.bend as K
import ./Tables.bend as T
import ./LAWS.bend as Laws
import ./PROOF.bend as P
import ./Target.bend as Target

def next(+index: Cmp, fixed: Bool, item: S.Value) -> S.Value:
  S.choose(S.bit(fixed),Q.load(1n,index,item),S.bit(False{}))

# A fixed-array result implies the outer row exists. Its element
# field can therefore be read at this point, even when the element
# ID itself will be rejected by the next helper call.
def guard(+scalar: Bool, +neg: Bool, +huge: Bool, +order: Cmp, +fixed: Bool, +item: Bool) ->
  {S.choose(S.bit(Bool.not(scalar)),
    next(order,P.eligible(neg,huge,Cmp.is_lt(order),fixed),S.bit(item)),S.bit(True{})) ==
   S.bit(Bool.or(scalar,Bool.and(P.eligible(neg,huge,Cmp.is_lt(order),fixed),item))) : S.Value}:
  match scalar neg huge order fixed:
    case True{} _ _ _ _:
      {==}
    case False{} True{} _ _ _:
      {==}
    case False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} GT{} _:
      {==}
    case False{} False{} False{} EQ{} _:
      {==}
    case False{} False{} False{} LT{} False{}:
      {==}
    case False{} False{} False{} LT{} True{}:
      {==}

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  +order = Nat.cmp(id,n)
  +row = S.row_at(xs,id)
  +e = S.cell(row,1n)
  +a = U.scalar(row)
  +b = U.fixed(row)
  +c = U.scalar(S.row_at(xs,e))
  # Both scalar calls check two fields. A separate kind call
  # contributes one further check in the unoptimized body.
  +helper = Nat.sub(T.helper_checks(Target.code()),4n)
  +item = U.path(xs,e,c,helper,2n,Q.Finish{})
  +read : Q.Rest = Q.ContinueWith{Q.load(1n,order,item),S.bit(False{})}
  +fixed = U.path(xs,id,b,helper,1n,read)
  +rest : Q.Rest = Q.Inverted{fixed,S.bit(True{})}
  +body = U.path(xs,id,a,helper,2n,rest)
  +p : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,P.source(xs,id,p),S.bit(Laws.answer(xs,id)),P.exact(xs,id,p)) :
    {body == _ : S.Value}
  %Equal.sym(S.Value,body,Q.resume(S.bit(U.result(xs,id,a)),rest),
    U.decide(xs,id,a,helper,2n,rest,{==},{==})) :
    {_ == S.bit(Laws.answer(xs,id)) : S.Value}
  %Equal.sym(S.Value,fixed,Q.resume(S.bit(U.result(xs,id,b)),read),
    U.decide(xs,id,b,helper,1n,read,{==},{==})) :
    {S.choose(S.bit(Bool.not(U.result(xs,id,a))),_,S.bit(True{})) ==
      S.bit(Laws.answer(xs,id)) : S.Value}
  %Equal.sym(S.Value,item,S.bit(U.result(xs,e,c)),U.decide(xs,e,c,helper,2n,Q.Finish{},{==},{==})) :
    {S.choose(S.bit(Bool.not(U.result(xs,id,a))),next(order,U.result(xs,id,b),_),S.bit(True{})) ==
      S.bit(Laws.answer(xs,id)) : S.Value}
  guard(U.result(xs,id,a),Z.high(63n,id),Z.high(63n,n),order,K.test(b,S.cell(row,0n)),U.result(xs,e,c))
