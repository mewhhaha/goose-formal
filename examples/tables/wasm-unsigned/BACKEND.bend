import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Scalar.bend as U
import ./TypeQuery.bend as K
import ./Query.bend as Q
import ./Tables.bend as T
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Target.bend as Target

def path(negative: Bool, past: Bool, order: Cmp, checks: Nat, flag: Q.Test) -> S.Value:
  K.branches(negative,past,S.bit(False{}),Q.control(flag,order,checks,Q.Finish{}))

def flags(+neg: Bool, +past: Bool, +order: Cmp, +checks: Nat, +flag: Q.Test) ->
  {path(neg,past,order,checks,flag) == P.fallback(neg,past,Cmp.is_lt(order),flag,S.Exact{}) : S.Value}:
  match neg past:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      Q.compiled(flag,order,checks,S.Exact{})

def decide(+a: Bool, +b: Bool, +c: Bool) ->
  {S.choose(S.bit(a),S.bit(True{}),S.choose(S.bit(Bool.not(b)),S.bit(c),S.bit(True{}))) ==
    S.bit(Bool.or(a,Bool.or(b,c))) : S.Value}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# At -O0 both type-kind calls survive. The optimized code inlines
# both and skips the final unsigned check after the signed guard.
def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  +checks = T.checks(Target.code())
  +helper = T.helper_checks(Target.code())
  +neg = Cmp.is_lt(Z.compare(id,0n))
  +past = Cmp.is_ge(Z.compare(id,n))
  +order = Nat.cmp(id,n)
  +flag = L.flag(xs,id)
  +tail = path(neg,past,order,checks,flag)
  +rest : Q.Rest = Q.Inverted{tail,S.bit(True{})}
  +b = U.path(xs,id,L.reference(),helper,0n,rest)
  +first : Q.Rest = Q.ContinueWith{S.bit(True{}),b}
  +a = U.path(xs,id,L.boolean(),helper,0n,first)
  +x = U.result(xs,id,L.boolean())
  +y = U.result(xs,id,L.reference())
  +z = L.marked(xs,id)
  +goal = S.bit(L.answer(xs,id))
  +p : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,P.source(xs,id,p),goal,P.exact(xs,id,p)) : {a == _ : S.Value}
  %Equal.sym(S.Value,a,Q.resume(S.bit(x),first),U.decide(xs,id,L.boolean(),helper,0n,first,{==},{==})) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,b,Q.resume(S.bit(y),rest),U.decide(xs,id,L.reference(),helper,0n,rest,{==},{==})) :
    {S.choose(S.bit(x),S.bit(True{}),_) == goal : S.Value}
  %Equal.sym(S.Value,tail,S.bit(z),Equal.trans(S.Value,tail,P.last(xs,id,S.Exact{}),S.bit(z),
    flags(neg,past,order,checks,flag),P.safe(Z.high(63n,id),Z.high(63n,n),id,n,flag,S.Exact{}))) :
    {S.choose(S.bit(x),S.bit(True{}),S.choose(S.bit(Bool.not(y)),_,S.bit(True{}))) == goal : S.Value}
  decide(x,y,z)
