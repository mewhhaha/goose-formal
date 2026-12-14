import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Tables.bend as T
import ./Query.bend as Q
import ./Lookup.bend as U
import ./PROOF.bend as P
import ./Target.bend as Target

def stable(checks: Nat, below: Bool, b: Cmp, fact: Nat) -> S.Value:
  S.choose(S.bit(below),Q.control(Q.Clear{fact,32n,4n},b,checks,Q.Finish{}),S.bit(False{}))

def select(checks: Nat, a: Cmp, symbol: Nat, rest: S.Value) -> S.Value:
  ok = Bool.not(Nat.is_ne(B.masked(64n,symbol,130n),0n))
  Q.load(checks,a,S.choose(S.bit(ok),rest,S.bit(False{})))

def flow(neg: Bool, past: Bool, +checks: Nat, a: Cmp, symbol: Nat, below: Bool, b: Cmp, fact: Nat) -> S.Value:
  answer = select(checks,a,symbol,stable(checks,below,b,fact))
  S.choose(S.bit(neg),S.bit(False{}),S.choose(S.bit(Bool.not(past)),answer,S.bit(False{})))

def finish(checks: Nat, +below: Bool, +b: Cmp, +ff: Nat, p: S.Policy) ->
  {stable(checks,below,b,ff) == P.stable(below,Cmp.is_lt(b),ff,p) : S.Value}:
  match below:
    case True{}:
      Q.compiled(Q.Clear{ff,32n,4n},b,checks,p)
    case False{}:
      {==}

def invert(+b: Bool, +rest: S.Value) ->
  {S.choose(S.bit(Bool.not(b)),rest,S.bit(False{})) == S.choose(S.bit(b),S.bit(False{}),rest) : S.Value}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def next(+checks: Nat, +a: Cmp, +sf: Nat, +rest: S.Value, p: S.Policy) ->
  {select(checks,a,sf,rest) ==
   S.choose(P.blocked(Cmp.is_lt(a),sf,p),S.bit(False{}),rest) : S.Value}:
  match checks a:
    case 0n LT{}:
      invert(Nat.is_ne(B.masked(64n,sf,130n),0n),rest)
    case 1n+n LT{}:
      invert(Nat.is_ne(B.masked(64n,sf,130n),0n),rest)
    case 0n EQ{}:
      {==}
    case 1n+n EQ{}:
      {==}
    case 0n GT{}:
      {==}
    case 1n+n GT{}:
      {==}

def branches(+neg: Bool, +past: Bool, +checks: Nat, +a: Cmp, +sf: Nat,
             +below: Bool, +b: Cmp, +ff: Nat, +p: S.Policy) ->
  {flow(neg,past,checks,a,sf,below,b,ff) ==
   P.source(neg,past,Cmp.is_lt(a),sf,below,Cmp.is_lt(b),ff,p) : S.Value}:
  match neg past:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      +done = P.stable(below,Cmp.is_lt(b),ff,p)
      %Equal.sym(S.Value,stable(checks,below,b,ff),done,finish(checks,below,b,ff,p)) :
        {select(checks,a,sf,_) == S.choose(P.blocked(Cmp.is_lt(a),sf,p),S.bit(False{}),done) : S.Value}
      next(checks,a,sf,done,p)

def Target.execution(syms,facts,i,r,s,a,h,b,m):
  +syms = syms
  +facts = facts
  +i = i
  branches(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(syms))),T.checks(Target.code()),
    Nat.cmp(i,S.rows(syms)),U.field(syms,i,5n),Cmp.is_lt(Z.compare(i,S.rows(facts))),
    Nat.cmp(i,S.rows(facts)),U.field(facts,i,0n),S.Modulo{m})
