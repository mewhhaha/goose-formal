import Base
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeQuery.bend as K

def rest() -> Q.Rest:
  Q.Inverted{S.view(L.normal()),S.view(L.packed())}

def swap(+b: Bool) ->
  {Q.resume(S.bit(b),rest()) == S.choose(S.bit(b),S.view(L.packed()),S.view(L.normal())) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def route(+v: S.Value, +b: Bool, ok: {v == S.bit(b) : S.Value}) ->
  {Q.resume(v,rest()) == S.choose(v,S.view(L.packed()),S.view(L.normal())) : S.Value}:
  %Equal.sym(S.Value,v,S.bit(b),ok) :
    {Q.resume(_,rest()) == S.choose(_,S.view(L.packed()),S.view(L.normal())) : S.Value}
  swap(b)

def Target.execution(xs,i,record,data,header,packed,normal,m):
  +xs = xs
  +i = i
  +n = S.rows(xs)
  +r = S.row_at(xs,i)
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +past = Cmp.is_ge(Z.compare(i,n))
  +order = Nat.cmp(i,n)
  +kind = S.cell(r,0n)
  +rule = L.rule(r)
  +p : S.Policy = S.Modulo{m}
  +v = P.test(xs,i,p)
  Equal.trans(S.Value,K.flow(neg,past,0n,order,2n,kind,rule,rest()),Q.resume(v,rest()),
    S.choose(v,S.view(L.packed()),S.view(L.normal())),
    K.followed(neg,past,0n,order,2n,kind,rule,rest(),p,{==}),
    route(v,L.select(xs,i),P.decision(xs,i,p)))
