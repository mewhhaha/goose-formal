import Base
import ./Bits.bend as B
import ./Guard.bend as G
import ./Lookup.bend as U
import ./Query.bend as Q
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def blocked(inside: Bool, symbol: Nat, +p: S.Policy) -> S.Value:
  flags = S.binary(S.BitAnd{64n},p,S.within(inside,S.word(symbol)),S.word(130n))
  S.binary(S.Ne{},p,flags,S.word(0n))

def stable(below: Bool, inside: Bool, fact: Nat, p: S.Policy) -> S.Value:
  S.choose(S.bit(below),Q.source(Q.Clear{fact,32n,4n},inside,p),S.bit(False{}))

def source(neg: Bool, past: Bool, a: Bool, symbol: Nat, below: Bool, b: Bool, fact: Nat, +p: S.Policy) -> S.Value:
  outside = S.choose(S.bit(neg),S.bit(True{}),S.bit(past))
  S.choose(outside,S.bit(False{}),S.choose(blocked(a,symbol,p),S.bit(False{}),stable(below,b,fact,p)))

def Allowed(inside: Bool, bound: Cmp) -> Type:
  match inside:
    case True{}:
      Unit
    case False{}:
      G.Overshoot(bound)

def fact(+hi: Cmp, +inside: Bool, +flags: Nat, ok: Allowed(inside,hi)) ->
  {stable(Cmp.is_lt(hi),inside,flags,S.Exact{}) ==
   S.bit(Bool.and(Cmp.is_lt(hi),Nat.is_eq(B.masked(32n,flags,4n),0n))) : S.Value}:
  match hi inside:
    case LT{} False{}:
      match ok:
    case EQ{} False{}:
      {==}
    case GT{} False{}:
      {==}
    case LT{} True{}:
      {==}
    case EQ{} True{}:
      {==}
    case GT{} True{}:
      {==}

def mask(+n: Nat, +ok: Bool) ->
  {S.choose(S.bit(Nat.is_ne(n,0n)),S.bit(False{}),S.bit(ok)) ==
   S.bit(Bool.and(Nat.is_eq(n,0n),ok)) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+y:
      {==}

def read(+hi: Cmp, +a: Bool, +sf: Nat, +last: Cmp, +b: Bool, +ff: Nat,
         syms: Allowed(a,hi), facts: Allowed(b,last)) ->
  {source(False{},Cmp.is_ge(hi),a,sf,Cmp.is_lt(last),b,ff,S.Exact{}) ==
   S.bit(L.accepted(False{},Cmp.is_ge(hi),sf,Cmp.is_lt(last),ff)) : S.Value}:
  match hi a:
    case EQ{} _:
      {==}
    case GT{} _:
      {==}
    case LT{} False{}:
      match syms:
    case LT{} True{}:
      +q = Cmp.is_lt(last)
      +ok = Bool.and(q,Nat.is_eq(B.masked(32n,ff,4n),0n))
      %Equal.sym(S.Value,stable(q,b,ff,S.Exact{}),S.bit(ok),fact(last,b,ff,facts)) :
        {S.choose(blocked(True{},sf,S.Exact{}),S.bit(False{}),_) ==
         S.bit(L.accepted(False{},False{},sf,q,ff)) : S.Value}
      mask(B.masked(64n,sf,130n),ok)

def allowed(+gt: Bool, +hi: Cmp, +a: Bool,
            p: G.Covered(a,Bool.pick(Cmp,gt,GT{},EQ{}),hi)) -> Allowed(a,hi):
  match gt a:
    case True{} True{}:
      Unit{}
    case False{} True{}:
      Unit{}
    case True{} False{}:
      p
    case False{} False{}:
      p

def permitted(+lo: Cmp, +hi: Cmp, +a: Bool, +sf: Nat, +last: Cmp, +b: Bool, +ff: Nat,
              syms: G.Covered(a,lo,hi), facts: G.Covered(b,lo,last)) ->
  {source(Cmp.is_lt(lo),Cmp.is_ge(hi),a,sf,Cmp.is_lt(last),b,ff,S.Exact{}) ==
   S.bit(L.accepted(Cmp.is_lt(lo),Cmp.is_ge(hi),sf,Cmp.is_lt(last),ff)) : S.Value}:
  match lo:
    case LT{}:
      {==}
    case EQ{}:
      read(hi,a,sf,last,b,ff,allowed(False{},hi,a,syms),allowed(False{},last,b,facts))
    case GT{}:
      read(hi,a,sf,last,b,ff,allowed(True{},hi,a,syms),allowed(True{},last,b,facts))

def L.index_safe(symbols,facts,i):
  +symbols = symbols
  +facts = facts
  +i = i
  +a = S.rows(symbols)
  +b = S.rows(facts)
  +lo = Z.compare(i,0n)
  +hi = Z.compare(i,a)
  +last = Z.compare(i,b)
  +sf = U.field(symbols,i,5n)
  +ff = U.field(facts,i,0n)
  +model = source(Cmp.is_lt(lo),Cmp.is_ge(hi),Nat.is_lt(i,a),sf,Cmp.is_lt(last),Nat.is_lt(i,b),ff,S.Exact{})
  +want = L.expected(symbols,facts,i)
  proof = permitted(lo,hi,Nat.is_lt(i,a),sf,last,Nat.is_lt(i,b),ff,G.covered(i,a),G.covered(i,b))
  %Equal.sym(S.Value,model,S.bit(want),proof) : {S.predicate(_) == Some{want} : Maybe<&2,Bool>}
  {==}

def Safety.total(symbols,facts,i):
  +symbols = symbols
  +facts = facts
  +i = i
  (L.expected(symbols,facts,i),L.index_safe(symbols,facts,i))
