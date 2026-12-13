import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Query.bend as Q

# Reusable rules for callers that combine multiple type tests.
def scalar(+row: List<&2,Nat>) -> K.Rule:
  K.Bound{K.EitherOf{K.EitherOf{K.EitherOf{K.KindIs{1n},K.KindIs{2n}},K.KindIs{4n}},
    K.BothOf{K.BothOf{K.KindIs{3n},K.Read{Q.EqualTo{S.cell(row,10n),0n}}},
      K.Read{Q.Negative{S.cell(row,14n)}}}}}

def slot(+row: List<&2,Nat>) -> K.Rule:
  +width = S.cell(row,2n)
  K.Bound{K.EitherOf{K.EitherOf{K.KindIs{2n},K.KindIs{4n}},
    K.BothOf{K.KindIs{3n},K.Read{Q.Either{Q.EqualTo{width,32n},Q.EqualTo{width,64n}}}}}}

def relative(row: List<&2,Nat>) -> K.Rule:
  K.BothOf{K.KindIs{7n},K.Read{Q.Nonnegative{S.cell(row,11n)}}}

def encoded(row: List<&2,Nat>) -> K.Rule:
  K.BothOf{K.KindIs{3n},K.Read{Q.Differs{S.cell(row,10n),0n}}}

def fixed(row: List<&2,Nat>) -> K.Rule:
  K.BothOf{K.KindIs{5n},K.Read{Q.EqualTo{S.cell(row,9n),0n}}}

# The rule describes a single query of the given table on any ID.
# Keep the three tests of the sign, length and row bound distinct.
def result(+xs: List<&2,List<&2,Nat>>, +id: Nat, rule: K.Rule) -> Bool:
  +n = S.rows(xs)
  K.decision(Z.high(63n,id),Z.high(63n,n),Nat.is_lt(id,n),rule,S.cell(S.row_at(xs,id),0n))

def source(+xs: List<&2,List<&2,Nat>>, +id: Nat, rule: K.Rule, p: S.Policy) -> S.Value:
  +n = S.rows(xs)
  +inside = Nat.is_lt(id,n)
  kind = K.lookup(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),inside,S.cell(S.row_at(xs,id),0n))
  K.eval(rule,kind,inside,p)

def path(+xs: List<&2,List<&2,Nat>>, +id: Nat, rule: K.Rule, helper: Nat, checks: Nat,
  rest: Q.Rest) -> S.Value:
  +n = S.rows(xs)
  K.flow(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),helper,Nat.cmp(id,n),checks,
    S.cell(S.row_at(xs,id),0n),rule,rest)

def correct(+xs: List<&2,List<&2,Nat>>, +id: Nat, +rule: K.Rule, +p: S.Policy,
  unknown: {K.eval(rule,S.word(0n),Nat.is_lt(id,S.rows(xs)),p) == S.bit(False{}) : S.Value}) ->
  {source(xs,id,rule,p) == S.bit(result(xs,id,rule)) : S.Value}:
  +n = S.rows(xs)
  K.classify_as(Z.high(63n,id),Z.high(63n,n),id,n,S.cell(S.row_at(xs,id),0n),rule,p,unknown)

def compiled(+xs: List<&2,List<&2,Nat>>, +id: Nat, +rule: K.Rule, +helper: Nat, +checks: Nat,
  +rest: Q.Rest, +p: S.Policy,
  strict: {S.Fault{} == K.eval(rule,S.Fault{},Nat.is_lt(id,S.rows(xs)),p) : S.Value}) ->
  {path(xs,id,rule,helper,checks,rest) == Q.resume(source(xs,id,rule,p),rest) : S.Value}:
  +n = S.rows(xs)
  K.followed(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),helper,Nat.cmp(id,n),checks,
    S.cell(S.row_at(xs,id),0n),rule,rest,p,strict)

def decide(+xs: List<&2,List<&2,Nat>>, +id: Nat, +rule: K.Rule, +helper: Nat, +checks: Nat,
  +rest: Q.Rest,
  unknown: {K.eval(rule,S.word(0n),Nat.is_lt(id,S.rows(xs)),S.Exact{}) == S.bit(False{}) : S.Value},
  strict: {S.Fault{} == K.eval(rule,S.Fault{},Nat.is_lt(id,S.rows(xs)),S.Exact{}) : S.Value}) ->
  {path(xs,id,rule,helper,checks,rest) == Q.resume(S.bit(result(xs,id,rule)),rest) : S.Value}:
  %correct(xs,id,rule,S.Exact{},unknown) :
    {path(xs,id,rule,helper,checks,rest) == Q.resume(_,rest) : S.Value}
  compiled(xs,id,rule,helper,checks,rest,S.Exact{},strict)
