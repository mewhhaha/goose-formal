import Base
import ./ArraySymbol.bend as A
import ./LAWS.bend as L
import ./Lookup.bend as U
import ./Model.bend as Model
import ./Query.bend as Q
import ./Rows.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S

def select(pure: Bool, negative: Bool, array: S.Value) -> S.Value:
  S.choose(S.bit(pure),S.bit(True{}),S.choose(S.bit(negative),array,S.bit(False{})))

def chosen(+pure: Bool, +neg: Bool, +array: S.Value, +domain: Bool, +yes: Bool,
           result: {S.predicate(array) == Q.needed(domain,yes) : Maybe<&2,Bool>}) ->
  {S.predicate(select(pure,neg,array)) ==
    Q.needed(L.required(pure,neg,domain),L.stable(pure,neg,yes)) : Maybe<&2,Bool>}:
  match pure neg:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      result

def L.receiver(types,syms,facts,i,field,pure):
  +types = types
  +syms = syms
  +facts = facts
  +i = i
  chosen(pure,L.negative(field),R.source(A.tests(types,syms,facts,i,0n),S.Exact{}),
    A.domain(types,syms,facts,i),A.answer(types,syms,facts,i),A.result(types,syms,facts,i))

def allowed(pure: Bool, neg: Bool, guard: S.Value) -> S.Value:
  S.choose(S.bit(pure),S.bit(True{}),S.choose(S.bit(neg),guard,S.bit(True{})))

def condition(+pure: Bool, +neg: Bool, +guard: S.Value, +domain: Bool, eq: {guard == S.bit(domain) : S.Value}) ->
  {allowed(pure,neg,guard) == S.bit(L.required(pure,neg,domain)) : S.Value}:
  match pure neg:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      eq

def Safety.total(types,syms,facts,i,field,pure,ok):
  +types = types
  +syms = syms
  +facts = facts
  +i = i
  +field = field
  +pure = pure
  +neg = L.negative(field)
  +domain = A.domain(types,syms,facts,i)
  +answer = L.stable(pure,neg,A.answer(types,syms,facts,i))
  +guard = A.entry(types,syms,facts,i)
  (answer,U.predicate(Model.run(types,syms,facts,i,field,pure),L.required(pure,neg,domain),answer,
    allowed(pure,neg,guard),L.receiver(types,syms,facts,i,field,pure),
    condition(pure,neg,guard,domain,A.domain_test(types,syms,facts,i)),ok))

def Safety.satisfiable():
  ([],([],([],(0n,(0n,(True{},{==}))))))

def check(+pure: Bool, +neg: Bool, +pre: S.Value, +test: S.Value,
          ok: {allowed(pure,neg,pre) == S.bit(True{}) : S.Value}) ->
  {select(pure,neg,S.choose(pre,test,S.Fault{})) == select(pure,neg,test) : S.Value}:
  match pure neg:
    case True{} _:
      {==}
    case False{} False{}:
      {==}
    case False{} True{}:
      %Equal.sym(S.Value,pre,S.bit(True{}),ok) : {S.choose(_,test,S.Fault{}) == test : S.Value}
      {==}

def Safety.calls(types,syms,facts,i,field,pure,ok):
  +types = types
  +syms = syms
  +facts = facts
  +i = i
  check(pure,L.negative(field),A.entry(types,syms,facts,i),
    R.source(A.tests(types,syms,facts,i,0n),S.Exact{}),ok)
