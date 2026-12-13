import Base
import ./Semantics.bend as S
import ./Target.bend as Target
import ./PROOF.bend as P

def fits(+n: Nat) -> {True{} == Nat.is_le(n,n) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      fits(i)

def require(b: Bool, next: S.Value) -> S.Value:
  S.choose(S.bit(b), next, S.Fault{})

def execution(+space: Bool, +size: Bool, xs: List<&2,Nat>, ys: List<&2,Nat>) -> S.Value:
  final = require(Bool.and(size,size),S.Good{S.Buffer{xs,ys}})
  copy = require(size,require(space,final))
  arena = require(space,require(space,copy))
  require(space,require(space,require(space,arena)))

def Target.execution(xs,ys,ptr,src,m):
  +xs = xs
  +ys = ys
  +n = S.count(ys)
  %fits(n) :
    {execution(_,Nat.is_eq(n,n),xs,ys) == P.source(Nat.is_eq(n,n),xs,ys) : S.Value}
  %P.valid(n) :
    {execution(True{},_,xs,ys) == P.source(_,xs,ys) : S.Value}
  {==}
