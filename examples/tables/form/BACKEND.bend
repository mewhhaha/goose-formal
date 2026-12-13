import Base
import ./Semantics.bend as S
import ./Scalar.bend as U
import ./Query.bend as Q
import ./Tables.bend as T
import ./LAWS.bend as Laws
import ./PROOF.bend as P
import ./Target.bend as Target

def branch(+relative: Bool, +stored: Bool) ->
  {S.choose(S.bit(relative),S.word(1n),S.choose(S.bit(Bool.not(stored)),S.word(0n),S.word(1n))) ==
    S.word(Laws.form(relative,stored)) : S.Value}:
  match relative stored:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  +row = S.row_at(xs,id)
  +a = U.relative(row)
  +b = U.encoded(row)
  +p : S.Policy = S.Modulo{m}
  +helper = Nat.sub(2n,T.checks(Target.code()))
  +out : Q.Rest = Q.Inverted{S.word(0n),S.word(1n)}
  +stored = U.path(xs,id,b,helper,1n,out)
  +rest : Q.Rest = Q.ContinueWith{S.word(1n),stored}
  +body = U.path(xs,id,a,helper,1n,rest)
  +source = P.select(U.source(xs,id,a,p),U.source(xs,id,b,p),p)
  %Equal.sym(S.Value,source,S.word(Laws.answer(xs,id)),P.exact(xs,id,p)) :
    {body == _ : S.Value}
  %Equal.sym(S.Value,body,Q.resume(S.bit(U.result(xs,id,a)),rest),
    U.decide(xs,id,a,helper,1n,rest,{==},{==})) :
    {_ == S.word(Laws.answer(xs,id)) : S.Value}
  %Equal.sym(S.Value,stored,Q.resume(S.bit(U.result(xs,id,b)),out),
    U.decide(xs,id,b,helper,1n,out,{==},{==})) :
    {S.choose(S.bit(U.result(xs,id,a)),S.word(1n),_) == S.word(Laws.answer(xs,id)) : S.Value}
  branch(U.result(xs,id,a),U.result(xs,id,b))
