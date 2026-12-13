import Base
import ./Semantics.bend as S
import ./Scalar.bend as U
import ./Query.bend as Q
import ./Tables.bend as T
import ./LAWS.bend as Laws
import ./PROOF.bend as P
import ./Target.bend as Target

def branch(+scalar: Bool, +slot: Bool) ->
  {S.choose(S.bit(scalar),S.bit(slot),S.bit(False{})) == S.bit(Bool.and(scalar,slot)) : S.Value}:
  match scalar:
    case True{}:
      {==}
    case False{}:
      {==}

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  +row = S.row_at(xs,id)
  +a = U.scalar(row)
  +b = U.slot(row)
  +p : S.Policy = S.Modulo{m}
  +checks = T.checks(Target.code())
  +helper = Nat.sub(checks,1n)
  +slot = U.path(xs,id,b,helper,checks,Q.Finish{})
  +rest : Q.Rest = Q.ContinueWith{slot,S.bit(False{})}
  +body = U.path(xs,id,a,helper,2n,rest)
  +source = P.gate(U.source(xs,id,a,p),U.source(xs,id,b,p))
  %Equal.sym(S.Value,source,S.bit(Laws.answer(xs,id)),P.exact(xs,id,p)) : {body == _ : S.Value}
  %Equal.sym(S.Value,body,Q.resume(S.bit(U.result(xs,id,a)),rest),
    U.decide(xs,id,a,helper,2n,rest,{==},{==})) :
    {_ == S.bit(Laws.answer(xs,id)) : S.Value}
  %Equal.sym(S.Value,slot,S.bit(U.result(xs,id,b)),
    U.decide(xs,id,b,helper,checks,Q.Finish{},{==},{==})) :
    {S.choose(S.bit(U.result(xs,id,a)),_,S.bit(False{})) == S.bit(Laws.answer(xs,id)) : S.Value}
  branch(U.result(xs,id,a),U.result(xs,id,b))
