import Base
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# Optimized code checks both indexes twice, the written one first.
def order(+a: Cmp,+b: Cmp,out: S.Atom) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(a)),S.Fault{},S.choose(S.bit(Cmp.is_lt(a)),
    S.choose(S.bit(Cmp.is_ge(b)),S.Fault{},S.choose(S.bit(Cmp.is_lt(b)),S.Good{out},S.Fault{})),S.Fault{}))

def paths(+a: Cmp,+b: Cmp,+out: S.Atom) ->
  {order(a,b,out) == S.within(Cmp.is_lt(b),S.within(Cmp.is_lt(a),S.Good{out})) : S.Value}:
  match a b:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,Nat>,+i: Nat) ->
  {order(Nat.cmp(i,S.rows(xs)),Nat.cmp(i,S.count(ys)),L.result(i,S.replaced(xs,i,0n,W.byte(ys,i)))) ==
   User.body(S.within(Nat.is_lt(i,S.count(ys)),S.fetch(ys,i)),xs,i) : S.Value}:
  +out = L.result(i,S.replaced(xs,i,0n,W.byte(ys,i)))
  +end = S.within(Nat.is_lt(i,S.count(ys)),S.within(Nat.is_lt(i,S.rows(xs)),S.Good{out}))
  %Equal.sym(S.Value,User.body(S.within(Nat.is_lt(i,S.count(ys)),S.fetch(ys,i)),xs,i),end,User.source(xs,ys,i)) :
    {order(Nat.cmp(i,S.rows(xs)),Nat.cmp(i,S.count(ys)),out) == _ : S.Value}
  paths(Nat.cmp(i,S.rows(xs)),Nat.cmp(i,S.count(ys)),out)

def Target.execution(last,xs,ys,i,r0,r1,r2,d1,h1,d2,h2,m):
  linked(xs,ys,i)
