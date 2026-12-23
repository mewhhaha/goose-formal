import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Target.bend as Target

# The optimizer inverts each guard so the stores precede the exits.
def inverted(+zero: Bool, +sign: Cmp, +order: Cmp, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value) ->
  {S.choose(S.bit(Bool.not(zero)),S.choose(S.bit(Cmp.is_ge(sign)),S.choose(S.bit(Cmp.is_lt(order)),a,b),c),d) ==
   S.choose(S.bit(zero),d,S.choose(S.bit(Cmp.is_lt(sign)),c,S.choose(S.bit(Cmp.is_ge(order)),b,a))) : S.Value}:
  match zero sign order:
    case True{} _ _: {==}
    case False{} LT{} _: {==}
    case False{} EQ{} LT{}: {==}
    case False{} EQ{} EQ{}: {==}
    case False{} EQ{} GT{}: {==}
    case False{} GT{} LT{}: {==}
    case False{} GT{} EQ{}: {==}
    case False{} GT{} GT{}: {==}

def exits(+stop: Nat, +symbol: Nat, +ref: Bool, +id: Nat) ->
  {S.choose(S.bit(Bool.not(Nat.is_eq(id,0n))),S.choose(S.bit(Cmp.is_ge(Z.compare(id,0n))),
     S.choose(S.bit(Cmp.is_lt(Z.compare(id,stop))),L.pair(Nat.is_eq(id,id),S.Word{id},True{},id),L.pair(False{},S.Word{id},ref,0n)),
     L.pair(False{},S.Limit{True{},0n},ref,0n)),L.pair(False{},S.Word{symbol},ref,0n)) ==
   S.choose(S.bit(Nat.is_eq(id,0n)),L.pair(False{},S.Word{symbol},ref,0n),
     S.choose(S.bit(Cmp.is_lt(Z.compare(id,0n))),L.pair(False{},S.Limit{True{},0n},ref,0n),
       S.choose(S.bit(Cmp.is_ge(Z.compare(id,stop))),L.pair(False{},S.Word{id},ref,0n),L.pair(Nat.is_eq(id,id),S.Word{id},True{},id)))) : S.Value}:
  inverted(Nat.is_eq(id,0n),Z.compare(id,0n),Z.compare(id,stop),L.pair(Nat.is_eq(id,id),S.Word{id},True{},id),
    L.pair(False{},S.Word{id},ref,0n),L.pair(False{},S.Limit{True{},0n},ref,0n),L.pair(False{},S.Word{symbol},ref,0n))

def Target.execution(stop,symbol,ref,field,id,p,q,m):
  match ref:
    case True{}: exits(stop,symbol,True{},id)
    case False{}: exits(stop,symbol,False{},id)
