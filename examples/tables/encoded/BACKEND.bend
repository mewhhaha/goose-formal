import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Scalar.bend as U
import ./Query.bend as Q
import ./TypeQuery.bend as K
import ./Tables.bend as T
import ./EncodedScalar.bend as P
import ./Target.bend as Target

def continuation(order: Cmp, len: Nat) -> Q.Rest:
  Q.ContinueWith{Q.load(1n,order,S.bit(Nat.is_eq(len,0n))),S.bit(False{})}

def run(negative: Bool, past: Bool, explicit: Nat, order: Cmp, storage: Nat, call: S.Value) -> S.Value:
  K.branches(negative,past,S.bit(False{}),
    Q.load(explicit,order,S.choose(S.bit(Nat.is_eq(storage,1n)),S.bit(True{}),call)))

def after(+negative: Bool, +past: Bool, +explicit: Nat, +order: Cmp, +storage: Nat,
  +relative: Bool, +len: Nat, +p: S.Policy) ->
  {run(negative,past,explicit,order,storage,Q.resume(S.bit(relative),continuation(order,len))) ==
   P.source(negative,past,Cmp.is_lt(order),storage,S.bit(relative),len,p) : S.Value}:
  match negative past explicit order:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} 0n LT{}:
      {==}
    case False{} False{} 1n+n LT{}:
      {==}
    case False{} False{} 0n EQ{}:
      {==}
    case False{} False{} 1n+n EQ{}:
      {==}
    case False{} False{} 0n GT{}:
      {==}
    case False{} False{} 1n+n GT{}:
      {==}

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  +row = S.row_at(xs,id)
  +rule = U.relative(row)
  +stored = S.cell(row,10n)
  +len = S.cell(row,11n)
  +neg = Cmp.is_lt(Z.compare(id,0n))
  +past = Cmp.is_ge(Z.compare(id,n))
  +order = Nat.cmp(id,n)
  +explicit = Nat.sub(T.checks(Target.code()),1n)
  +rest = continuation(order,len)
  +call = U.path(xs,id,rule,explicit,1n,rest)
  +p : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,U.source(xs,id,rule,p),S.bit(U.result(xs,id,rule)),U.correct(xs,id,rule,p,{==})) :
    {run(neg,past,explicit,order,stored,call) ==
     P.source(neg,past,Cmp.is_lt(order),stored,_,len,p) : S.Value}
  %Equal.sym(S.Value,call,Q.resume(S.bit(U.result(xs,id,rule)),rest),
    U.decide(xs,id,rule,explicit,1n,rest,{==},{==})) :
    {run(neg,past,explicit,order,stored,_) ==
     P.source(neg,past,Cmp.is_lt(order),stored,S.bit(U.result(xs,id,rule)),len,p) : S.Value}
  after(neg,past,explicit,order,stored,U.result(xs,id,rule),len,p)
