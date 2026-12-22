import Base
import ./Bounds.bend as A
import ./FloatFold.bend as F
import ./Grid.bend as G
import ./ProbeStep.bend as P
import ./Residue.bend as R
import ./Semantics.bend as S

# Aggregate budgets are nonnegative. Their maximum bounds both
# operands regardless of which signed value is selected by the body.
def bump(+test: Bool,+a: Nat,+b: Nat) ->
  {Bool.pick(Nat,test,1n+b,1n+a) == 1n+Bool.pick(Nat,test,b,a) : Nat}:
  match test:
    case True{}: {==}
    case False{}: {==}

def maxLeft(+a: Nat,+b: Nat) -> G.Le(a,S.region_max(a,b)):
  match a b:
    case 0n _: Unit{}
    case 1n+i 0n: R.self(1n+i)
    case 1n+ +i 1n+ +j:
      %Equal.sym(Nat,S.region_max(1n+i,1n+j),1n+S.region_max(i,j),bump(Nat.is_lt(i,j),i,j)) :
        G.Le(1n+i,_)
      maxLeft(i,j)

def maxRight(+a: Nat,+b: Nat) -> G.Le(b,S.region_max(a,b)):
  match a b:
    case _ 0n: Unit{}
    case 0n 1n+j: R.self(1n+j)
    case 1n+ +i 1n+ +j:
      %Equal.sym(Nat,S.region_max(1n+i,1n+j),1n+S.region_max(i,j),bump(Nat.is_lt(i,j),i,j)) :
        G.Le(1n+j,_)
      maxRight(i,j)

def selected(+test: Bool,+a: Nat,+b: Nat,+n: Nat,p: G.Le(a,n),q: G.Le(b,n)) ->
  G.Le(Bool.pick(Nat,test,b,a),n):
  match test:
    case True{}: q
    case False{}: p

def least(+a: Nat,+b: Nat,+n: Nat,p: G.Le(a,n),q: G.Le(b,n)) -> G.Le(S.region_max(a,b),n):
  selected(Nat.is_lt(a,b),a,b,n,p,q)

def maximum(+a: Nat,+b: Nat,+c: Nat) ->
  {S.region_max(S.region_max(a,b),c) == S.region_max(a,S.region_max(b,c)) : Nat}:
  +ab = S.region_max(a,b)
  +bc = S.region_max(b,c)
  +l = S.region_max(ab,c)
  +r = S.region_max(a,bc)
  P.same(l,r,
    least(ab,c,r,
      least(a,b,r,maxLeft(a,bc),G.chain(b,bc,r,maxLeft(b,c),maxRight(a,bc))),
      G.chain(c,bc,r,maxRight(b,c),maxRight(a,bc))),
    least(a,bc,l,G.chain(a,ab,l,maxLeft(a,b),maxLeft(ab,c)),
      least(b,c,l,G.chain(b,ab,l,maxRight(a,b),maxLeft(ab,c)),maxRight(ab,c))))

def joinLeft(+largest: Bool,+a: Nat,+b: Nat) -> G.Le(a,S.region_join(largest,a,b)):
  match largest:
    case True{}: maxLeft(a,b)
    case False{}: A.room(a,1n+a,b,R.self(a))

def joinRight(+largest: Bool,+a: Nat,+b: Nat) -> G.Le(b,S.region_join(largest,a,b)):
  match largest:
    case True{}: maxRight(a,b)
    case False{}: F.smaller(a,b)

def joinAssoc(+largest: Bool,+a: Nat,+b: Nat,+c: Nat) ->
  {S.region_join(largest,S.region_join(largest,a,b),c) ==
   S.region_join(largest,a,S.region_join(largest,b,c)) : Nat}:
  match largest:
    case True{}: maximum(a,b,c)
    case False{}: G.assoc(a,b,c)

def zeroLeft(+largest: Bool,+a: Nat) -> {S.region_join(largest,0n,a) == a : Nat}:
  match largest a:
    case False{} _: {==}
    case True{} 0n: {==}
    case True{} 1n+_: {==}

def zeroRight(+largest: Bool,+a: Nat) -> {S.region_join(largest,a,0n) == a : Nat}:
  match largest a:
    case False{} n: A.right_zero(n)
    case True{} 0n: {==}
    case True{} 1n+_: {==}
