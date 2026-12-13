import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Query.bend as Q
import ./Tables.bend as T
import ./PROOF.bend as P
import ./Target.bend as Target

def choose(slice: Bool, order: Cmp, stored: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(slice)),Q.load(1n,order,S.word(stored)),S.word(5n))

def dispatch(+slice: Bool, +order: Cmp, +stored: Nat) ->
  {choose(slice,order,stored) ==
    S.choose(S.bit(slice),S.word(5n),S.within(Cmp.is_lt(order),S.word(stored))) : S.Value}:
  match slice order:
    case True{} _:
      {==}
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}

def branches(+neg: Bool, +past: Bool, +explicit: Nat, +order: Cmp, +kind: Nat, +stored: Nat, p: S.Policy) ->
  {K.branches(neg,past,choose(False{},order,stored),
    Q.load(explicit,order,choose(Nat.is_eq(kind,6n),order,stored))) ==
    P.select(K.lookup(neg,past,Cmp.is_lt(order),kind),Cmp.is_lt(order),stored,p) : S.Value}:
  match neg past explicit order:
    case True{} _ _ _:
      dispatch(False{},order,stored)
    case False{} True{} _ _:
      dispatch(False{},order,stored)
    case False{} False{} 0n LT{}:
      dispatch(Nat.is_eq(kind,6n),LT{},stored)
    case False{} False{} 1n+n LT{}:
      dispatch(Nat.is_eq(kind,6n),LT{},stored)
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
  branches(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),T.helper_checks(Target.code()),
    Nat.cmp(id,n),S.cell(row,0n),S.cell(row,9n),S.Modulo{m})
