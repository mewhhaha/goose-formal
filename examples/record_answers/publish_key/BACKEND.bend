import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Target.bend as Target

# The optimizer inverts both guards so the stores precede the exits.
def inverted(+sign: Cmp, +order: Cmp, +a: S.Value, +b: S.Value, +c: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),S.choose(S.bit(Cmp.is_lt(order)),a,b),c) ==
   S.choose(S.bit(Cmp.is_lt(sign)),c,S.choose(S.bit(Cmp.is_ge(order)),b,a)) : S.Value}:
  match sign order:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def exits(+stop: Nat, +ref: Bool, +field: Nat, +id: Nat, +flag: Bool, +next: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(Z.compare(id,0n))),
     S.choose(S.bit(Cmp.is_lt(Z.compare(id,stop))),L.pair(Nat.is_eq(next,id),S.Word{id},flag,next),L.pair(False{},S.Word{id},ref,field)),
     L.pair(False{},S.Limit{True{},0n},ref,field)) ==
   S.choose(S.bit(Cmp.is_lt(Z.compare(id,0n))),L.pair(False{},S.Limit{True{},0n},ref,field),
     S.choose(S.bit(Cmp.is_ge(Z.compare(id,stop))),L.pair(False{},S.Word{id},ref,field),
       L.pair(Nat.is_eq(next,id),S.Word{id},flag,next))) : S.Value}:
  inverted(Z.compare(id,0n),Z.compare(id,stop),L.pair(Nat.is_eq(next,id),S.Word{id},flag,next),
    L.pair(False{},S.Word{id},ref,field),L.pair(False{},S.Limit{True{},0n},ref,field))

def Target.execution(stop,symbol,ref,field,id,flag,p,q,m):
  match ref flag:
    case True{} True{}:
      +id = id
      exits(stop,True{},field,id,True{},id)
    case True{} False{}:
      +field = field
      exits(stop,True{},field,id,False{},field)
    case False{} True{}:
      +id = id
      exits(stop,False{},field,id,True{},id)
    case False{} False{}:
      +field = field
      exits(stop,False{},field,id,False{},field)
