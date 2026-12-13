import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Owner.bend as O
import ./Query.bend as Q
import ./Tables.bend as T
import ./PROOF.bend as P
import ./Target.bend as Target

def step(explicit: Nat, order: Cmp, result: Bool, width: Nat, rest: S.Value) -> S.Value:
  Q.load(explicit,order,S.choose(S.bit(Bool.not(result)),rest,S.word(width)))

def widths(+explicit: Nat, +order: Cmp, +count: Nat) -> S.Value:
  step(explicit,order,Cmp.is_lt(Z.compare(count,256n)),1n,
    step(explicit,order,Z.fits(16n,count),2n,step(explicit,order,Z.fits(32n,count),4n,S.word(8n))))

def reversed(+a: Bool, +b: Bool, +c: Bool) ->
  {S.choose(S.bit(Bool.not(a)),S.choose(S.bit(Bool.not(b)),
    S.choose(S.bit(Bool.not(c)),S.word(8n),S.word(4n)),S.word(2n)),S.word(1n)) ==
    S.choose(S.bit(a),S.word(1n),S.choose(S.bit(b),S.word(2n),
      S.choose(S.bit(c),S.word(4n),S.word(8n)))) : S.Value}:
  match a b c:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def measured(+explicit: Nat, +count: Nat, +p: S.Policy) ->
  {widths(explicit,LT{},count) == P.source(True{},count,p) : S.Value}:
  match explicit:
    case 0n:
      reversed(Cmp.is_lt(Z.compare(count,256n)),Z.fits(16n,count),Z.fits(32n,count))
    case 1n+n:
      reversed(Cmp.is_lt(Z.compare(count,256n)),Z.fits(16n,count),Z.fits(32n,count))

def dispatch(+different: Bool, +v: S.Value, +body: S.Value, +width: S.Value,
  +count: Nat, +p: S.Policy,
  lookup: {body == Q.resume(v,Q.Inverted{width,S.word(0n)}) : S.Value},
  measured: {width == P.source(True{},count,p) : S.Value}) ->
  {S.choose(S.bit(different),S.word(0n),body) ==
    S.choose(S.choose(S.bit(different),S.bit(True{}),v),S.word(0n),P.source(True{},count,p)) : S.Value}:
  match different:
    case True{}:
      {==}
    case False{}:
      %measured : {body == S.choose(v,S.word(0n),_) : S.Value}
      Equal.trans(S.Value,body,Q.resume(v,Q.Inverted{width,S.word(0n)}),S.choose(v,S.word(0n),width),
        lookup,Q.uninvert(v,S.word(0n),width))

def run(small: Bool, neg: Bool, past: Bool, +explicit: Nat, +order: Cmp,
  kind: Nat, +array: Nat, +count: Nat) -> S.Value:
  rest : Q.Rest = Q.Inverted{widths(explicit,order,count),S.word(0n)}
  body = O.run(True{},small,neg,past,explicit,order,explicit,kind,array,count,rest)
  Q.load(1n,order,S.choose(S.bit(Nat.is_ne(array,2n)),S.word(0n),body))

def compiled(+small: Bool, +neg: Bool, +past: Bool, +explicit: Nat, +order: Cmp,
  +kind: Nat, +array: Nat, +count: Nat, +p: S.Policy) ->
  {run(small,neg,past,explicit,order,kind,array,count) ==
    P.select(Cmp.is_lt(order),array,count,
      O.source(True{},small,neg,past,Cmp.is_lt(order),kind,array,count,p),p) : S.Value}:
  match order:
    case EQ{}:
      {==}
    case GT{}:
      {==}
    case LT{}:
      +width = widths(explicit,LT{},count)
      +rest : Q.Rest = Q.Inverted{width,S.word(0n)}
      v = O.source(True{},small,neg,past,True{},kind,array,count,p)
      body = O.run(True{},small,neg,past,explicit,LT{},explicit,kind,array,count,rest)
      dispatch(Nat.is_ne(array,2n),v,body,width,count,p,
        O.compiled(small,neg,past,explicit,LT{},explicit,True{},kind,array,count,rest,p),
        measured(explicit,count,p))

def Target.execution(xs,id,record,data,header,m):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  +row = S.row_at(xs,id)
  # Optimized code retains two explicit row checks, both before
  # selecting a prefix. Direct calls retain all three count checks.
  compiled(O.rejected(True{},id),Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),
    Nat.sub(T.checks(Target.code()),2n),Nat.cmp(id,n),S.cell(row,0n),
    S.cell(row,9n),S.cell(row,2n),S.Modulo{m})
