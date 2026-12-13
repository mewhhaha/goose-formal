import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Tables.bend as T
import ./Query.bend as Q
import ./PROOF.bend as P
import ./Target.bend as Target

def tests(+value: Nat) -> Q.Test:
  a : Q.Test = Q.Either{Q.Given{Nat.is_eq(value,5n)}, Q.Given{Nat.is_eq(value,6n)}}
  b : Q.Test = Q.Either{a, Q.Given{Nat.is_eq(value,8n)}}
  c : Q.Test = Q.Either{b, Q.Given{Nat.is_eq(value,7n)}}
  Q.Either{c, Q.Given{Nat.is_eq(value,9n)}}

def branches(+negative: Bool, +past: Bool, +explicit: Nat, +order: Cmp, +value: Nat, +p: S.Policy) ->
  {S.choose(S.bit(negative), S.bit(True{}), S.choose(S.bit(Bool.not(past)),
    Q.load(explicit,order,Q.control(tests(value),LT{},0n,Q.Finish{})), S.bit(True{}))) ==
   S.choose(S.choose(S.bit(negative), S.bit(True{}), S.bit(past)), S.bit(True{}),
    P.read(Cmp.is_lt(order),value,p)) : S.Value}:
  match negative past explicit order:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} 0n LT{}:
      Q.compiled(tests(value),LT{},0n,p)
    case False{} False{} 0n EQ{}:
      {==}
    case False{} False{} 0n GT{}:
      {==}
    case False{} False{} 1n+n LT{}:
      Q.compiled(tests(value),LT{},0n,p)
    case False{} False{} 1n+n EQ{}:
      {==}
    case False{} False{} 1n+n GT{}:
      {==}

def Target.execution(xs, id, record, data, header, m):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  branches(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),T.checks(Target.code()),
    Nat.cmp(id,n),S.cell(S.row_at(xs,id),0n),S.Modulo{m})
