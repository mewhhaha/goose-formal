import Base
import ./Bits.bend as B
import ./Guard.bend as G
import ./Lookup.bend as U
import ./Query.bend as Q
import ./Rows.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# The optimizer checks the index against facts. Its separate symbol
# table must contain the same row when that first test succeeds.
def tests(+types: List<&2,List<&2,Nat>>, +syms: List<&2,List<&2,Nat>>, +facts: List<&2,List<&2,Nat>>,
          +i: Nat, explicit: Nat) -> R.Tree:
  +a = Nat.cmp(i,S.rows(syms))
  b = Nat.cmp(i,S.rows(facts))
  +ty = U.field(syms,i,1n)
  nonneg = R.given(Cmp.is_ge(Z.compare(i,0n)))
  below = R.given(Cmp.is_lt(Z.compare(i,S.rows(facts))))
  symbol : R.Tree = R.Test{a,1n,Q.Clear{U.field(syms,i,5n),64n,130n}}
  fact : R.Tree = R.Test{b,explicit,Q.Clear{U.field(facts,i,0n),32n,4n}}
  valid : R.Tree = R.Test{a,1n,Q.Nonnegative{ty}}
  linked : R.Tree = R.Link{a,1n,types,ty,0n,5n,1n}
  R.both(R.both(R.both(R.both(R.both(nonneg,below),symbol),fact),valid),linked)

def initial(+facts: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  Bool.and(Cmp.is_ge(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,S.rows(facts))))

def clear(sf: Nat, ff: Nat, ty: Nat) -> Bool:
  Bool.and(Bool.and(Nat.is_eq(B.masked(64n,sf,130n),0n),Nat.is_eq(B.masked(32n,ff,4n),0n)),
    Cmp.is_ge(Z.compare(ty,0n)))

def inspect(+syms: List<&2,List<&2,Nat>>, facts: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  clear(U.field(syms,i,5n),U.field(facts,i,0n),U.field(syms,i,1n))

def valid(start: Bool, symbols: Bool, active: Bool, types: Bool) -> Bool:
  Bool.or(Bool.not(start),Bool.and(symbols,Bool.or(Bool.not(active),types)))

def domain(types: List<&2,List<&2,Nat>>, +syms: List<&2,List<&2,Nat>>, +facts: List<&2,List<&2,Nat>>,
           +i: Nat) -> Bool:
  valid(initial(facts,i),U.inside(syms,i),inspect(syms,facts,i),U.inside(types,U.field(syms,i,1n)))

def answer(types: List<&2,List<&2,Nat>>, +syms: List<&2,List<&2,Nat>>, +facts: List<&2,List<&2,Nat>>,
           +i: Nat) -> Bool:
  Bool.and(initial(facts,i),Bool.and(inspect(syms,facts,i),Nat.is_eq(U.field(types,U.field(syms,i,1n),0n),5n)))

def Ready(start: Bool, hit: Bool) -> Type:
  match start hit:
    case True{} False{}:
      Empty
    case _ _:
      Unit

def ready(+lo: Cmp, +hi: Cmp, +inside: Bool, safe: G.Covered(inside,lo,hi)) ->
  Ready(Bool.and(Cmp.is_ge(lo),Cmp.is_lt(hi)),inside):
  match lo hi inside:
    case LT{} _ _:
      Unit{}
    case EQ{} LT{} False{}:
      safe
    case GT{} LT{} False{}:
      safe
    case EQ{} LT{} True{}:
      Unit{}
    case GT{} LT{} True{}:
      Unit{}
    case EQ{} EQ{} _:
      Unit{}
    case GT{} EQ{} _:
      Unit{}
    case EQ{} GT{} _:
      Unit{}
    case GT{} GT{} _:
      Unit{}

def first(+lo: Bool, +hi: Bool) ->
  {Q.join(True{},Some{lo},Some{hi}) == Some{Bool.and(lo,hi)} : Maybe<&2,Bool>}:
  match lo:
    case True{}:
      {==}
    case False{}:
      {==}

def outcome(start: Maybe<&2,Bool>, +sa: Bool, +fa: Bool, sf: Bool, ff: Bool,
            positive: Bool, hit: Bool, array: Bool) -> Maybe<&2,Bool>:
  symbol = Q.join(True{},start,Q.needed(sa,sf))
  fact = Q.join(True{},symbol,Q.needed(fa,ff))
  index = Q.join(True{},fact,Q.needed(sa,positive))
  Q.join(True{},index,R.gate(sa,Q.needed(hit,array)))

def finish(+sf: Bool, +ff: Bool, +positive: Bool, +ty: Bool, +array: Bool) ->
  {outcome(Some{True{}},True{},True{},sf,ff,positive,ty,array) ==
   Q.needed(Bool.or(Bool.not(Bool.and(Bool.and(sf,ff),positive)),ty),
            Bool.and(Bool.and(Bool.and(sf,ff),positive),array)) : Maybe<&2,Bool>}:
  match sf ff positive:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def admitted(+start: Bool, +sa: Bool, +fa: Bool, +sf: Bool, +ff: Bool, +positive: Bool, +ty: Bool,
             +array: Bool, ok: Ready(start,fa)) ->
  {outcome(Some{start},sa,fa,sf,ff,positive,ty,array) ==
   Q.needed(valid(start,sa,Bool.and(Bool.and(sf,ff),positive),ty),
            Bool.and(start,Bool.and(Bool.and(Bool.and(sf,ff),positive),array))) : Maybe<&2,Bool>}:
  match start sa fa:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} False{}:
      match ok:
    case True{} True{} True{}:
      finish(sf,ff,positive,ty,array)

def exact(+types: List<&2,List<&2,Nat>>, +syms: List<&2,List<&2,Nat>>, +facts: List<&2,List<&2,Nat>>,
          +i: Nat, checks: Nat) ->
  {R.outcome(tests(types,syms,facts,i,checks)) ==
   Q.needed(domain(types,syms,facts,i),answer(types,syms,facts,i)) : Maybe<&2,Bool>}:
  +lo = Z.compare(i,0n)
  +hi = Z.compare(i,S.rows(facts))
  +start = initial(facts,i)
  +sa = U.inside(syms,i)
  +fa = U.inside(facts,i)
  +sf = Nat.is_eq(B.masked(64n,U.field(syms,i,5n),130n),0n)
  +ff = Nat.is_eq(B.masked(32n,U.field(facts,i,0n),4n),0n)
  +ty = U.field(syms,i,1n)
  +pos = Cmp.is_ge(Z.compare(ty,0n))
  +hit = U.inside(types,ty)
  +array = Nat.is_eq(U.field(types,ty,0n),5n)
  %Equal.sym(Maybe<&2,Bool>,Q.join(True{},Some{Cmp.is_ge(lo)},Some{Cmp.is_lt(hi)}),
    Some{start},first(Cmp.is_ge(lo),Cmp.is_lt(hi))) :
    {outcome(_,sa,fa,sf,ff,pos,hit,array) ==
     Q.needed(domain(types,syms,facts,i),answer(types,syms,facts,i)) : Maybe<&2,Bool>}
  admitted(start,sa,fa,sf,ff,pos,hit,array,ready(lo,hi,fa,G.covered(i,S.rows(facts))))

def result(+types: List<&2,List<&2,Nat>>, +syms: List<&2,List<&2,Nat>>, +facts: List<&2,List<&2,Nat>>, +i: Nat) ->
  {S.predicate(R.source(tests(types,syms,facts,i,0n),S.Exact{})) ==
   Q.needed(domain(types,syms,facts,i),answer(types,syms,facts,i)) : Maybe<&2,Bool>}:
  +t = tests(types,syms,facts,i,0n)
  Equal.trans(Maybe<&2,Bool>,S.predicate(R.source(t,S.Exact{})),R.outcome(t),
    Q.needed(domain(types,syms,facts,i),answer(types,syms,facts,i)),
    R.predicate(t),exact(types,syms,facts,i,0n))

# The entry test mirrors the set of reached reads. A missing type is
# irrelevant until both masks pass and the symbol has a type number.
def guard(start: S.Value, +sa: Bool, fa: Bool, sf: Nat, ff: Nat, +ty: Nat, n: Nat) -> S.Value:
  test : Q.Test = Q.Clear{sf,64n,130n}
  attrs = S.binary(S.And{},S.Exact{},Q.source(test,sa,S.Exact{}),
    Q.source(Q.Clear{ff,32n,4n},fa,S.Exact{}))
  active = S.binary(S.And{},S.Exact{},attrs,Q.source(Q.Nonnegative{ty},sa,S.Exact{}))
  hit = S.binary(S.Lt{},S.Exact{},S.within(sa,S.word(ty)),S.word(n))
  S.choose(start,S.choose(S.bit(sa),S.choose(active,hit,S.bit(True{})),S.bit(False{})),S.bit(True{}))

def demand(+sf: Bool, +ff: Bool, +pos: Bool, +hit: Bool) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(sf),S.bit(ff)),S.bit(pos)),
      S.bit(hit),S.bit(True{})) ==
   S.bit(Bool.or(Bool.not(Bool.and(Bool.and(sf,ff),pos)),hit)) : S.Value}:
  match sf ff pos:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def reached(+start: Bool, +sa: Bool, +fa: Bool, +sf: Nat, +ff: Nat, +ty: Nat, +n: Nat, ok: Ready(start,fa)) ->
  {guard(S.bit(start),sa,fa,sf,ff,ty,n) == S.bit(valid(start,sa,clear(sf,ff,ty),Nat.is_lt(ty,n))) : S.Value}:
  match start sa fa:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} False{}:
      match ok:
    case True{} True{} True{}:
      demand(Nat.is_eq(B.masked(64n,sf,130n),0n),Nat.is_eq(B.masked(32n,ff,4n),0n),
        Cmp.is_ge(Z.compare(ty,0n)),Nat.is_lt(ty,n))

def entry(types: List<&2,List<&2,Nat>>, +syms: List<&2,List<&2,Nat>>, +facts: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  first = S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(Z.compare(i,0n))),S.bit(Cmp.is_lt(Z.compare(i,S.rows(facts)))))
  guard(first,U.inside(syms,i),U.inside(facts,i),U.field(syms,i,5n),U.field(facts,i,0n),U.field(syms,i,1n),S.rows(types))

def domain_test(+types: List<&2,List<&2,Nat>>, +syms: List<&2,List<&2,Nat>>, +facts: List<&2,List<&2,Nat>>, +i: Nat) ->
  {entry(types,syms,facts,i) == S.bit(domain(types,syms,facts,i)) : S.Value}:
  +lo = Z.compare(i,0n)
  +hi = Z.compare(i,S.rows(facts))
  +sa = U.inside(syms,i)
  +fa = U.inside(facts,i)
  +sf = U.field(syms,i,5n)
  +ff = U.field(facts,i,0n)
  +ty = U.field(syms,i,1n)
  +n = S.rows(types)
  +head = S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(lo)),S.bit(Cmp.is_lt(hi)))
  %Equal.sym(S.Value,head,S.bit(initial(facts,i)),Q.conjunction(Cmp.is_ge(lo),Cmp.is_lt(hi))) :
    {guard(_,sa,fa,sf,ff,ty,n) == S.bit(domain(types,syms,facts,i)) : S.Value}
  reached(initial(facts,i),sa,fa,sf,ff,ty,n,ready(lo,hi,fa,G.covered(i,S.rows(facts))))
