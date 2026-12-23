import Base
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Optimized code checks the index twice.
def paths(order: Cmp,+out: S.Atom) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),S.Good{out},S.Fault{})) ==
    S.within(Cmp.is_lt(order),S.Good{out}) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def linked(+xs: List<&2,List<&2,Nat>>,+i: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(Nat.cmp(i,S.rows(xs)))),S.Fault{},
     S.choose(S.bit(Cmp.is_lt(Nat.cmp(i,S.rows(xs)))),S.Good{L.result(i,S.replaced(xs,i,0n,255n))},S.Fault{})) ==
   User.body(S.set_row(xs,i,0n,255n),xs,i) : S.Value}:
  +out = L.result(i,S.replaced(xs,i,0n,255n))
  %Equal.sym(S.Value,User.body(S.set_row(xs,i,0n,255n),xs,i),S.within(Nat.is_lt(i,S.rows(xs)),S.Good{out}),User.source(xs,i)) :
    {S.choose(S.bit(Cmp.is_ge(Nat.cmp(i,S.rows(xs)))),S.Fault{},
      S.choose(S.bit(Cmp.is_lt(Nat.cmp(i,S.rows(xs)))),S.Good{out},S.Fault{})) == _ : S.Value}
  paths(Nat.cmp(i,S.rows(xs)),out)

def Target.execution(last,xs,i,r0,r1,d,h,m):
  linked(xs,i)
