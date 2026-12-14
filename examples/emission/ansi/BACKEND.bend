import Base
import ./Bounds.bend as A
import ./Semantics.bend as S
import ./LebMachine.bend as H
import ./Target.bend as Target
import ./PROOF.bend as P

def inside(+n: Nat) -> {True{} == Nat.is_lt(n,1n+n) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      inside(i)

def space(+n: Nat, k: Nat) -> {True{} == Nat.is_le(n,Nat.add(k,n)) : Bool}:
  match n k:
    case 0n 0n:
      {==}
    case 0n 1n+j:
      {==}
    case 1n+i 0n:
      space(i,0n)
    case 1n+i 1n+j:
      +i = i
      +j = j
      %Equal.sym(Nat,Nat.add(j,1n+i),1n+Nat.add(j,i),A.right_succ(j,i)) :
        {True{} == Nat.is_le(i,_) : Bool}
      space(i,1n+j)

def check(b: Bool, next: S.Value) -> S.Value:
  S.choose(S.bit(b),next,S.Fault{})

def sequence(+cap: Bool, +copy: Bool, +size: Bool, +last: Bool, +end: Bool, equal: Bool,
             xs: List<&2,Nat>, code: List<&2,Nat>) -> S.Value:
  result = check(equal,S.Good{S.Buffer{xs,27n <> 91n <> S.append(code,109n)}})
  byte = check(last,check(end,check(end,check(Bool.and(size,last),result))))
  block = check(copy,check(copy,check(size,check(copy,byte))))
  check(cap,check(copy,check(cap,block)))

def machine(+n: Nat, +end: Nat, +width: Nat, xs: List<&2,Nat>, code: List<&2,Nat>) -> S.Value:
  # 'size' checks the slice length and the current position. The
  # header and the arena cursor have separate final length checks.
  sequence(Nat.is_le(n,3n+n),Nat.is_le(n,1n+n),Nat.is_eq(n,n),Nat.is_lt(n,1n+n),
    Nat.is_le(end,1n+n),Bool.and(Nat.is_eq(1n+n,width),Nat.is_eq(end,width)),xs,code)

def both(+test: Bool) -> Bool:
  Bool.and(test,test)

def aligned(+n: Nat, +xs: List<&2,Nat>, +code: List<&2,Nat>) ->
  {machine(n,1n+n,1n+n,xs,code) == P.source(Nat.is_eq(n,n),xs,code) : S.Value}:
  +goal = P.source(Nat.is_eq(n,n),xs,code)
  %space(n,3n) :
    {sequence(_,Nat.is_le(n,1n+n),Nat.is_eq(n,n),Nat.is_lt(n,1n+n),
      Nat.is_le(n,n),both(Nat.is_eq(n,n)),xs,code) == goal : S.Value}
  %space(n,1n) :
    {sequence(True{},_,Nat.is_eq(n,n),Nat.is_lt(n,1n+n),
      Nat.is_le(n,n),both(Nat.is_eq(n,n)),xs,code) == goal : S.Value}
  %inside(n) :
    {sequence(True{},True{},Nat.is_eq(n,n),_,Nat.is_le(n,n),both(Nat.is_eq(n,n)),xs,code) == goal : S.Value}
  %space(n,0n) :
    {sequence(True{},True{},Nat.is_eq(n,n),True{},_,both(Nat.is_eq(n,n)),xs,code) == goal : S.Value}
  %P.valid(n) :
    {sequence(True{},True{},_,True{},True{},both(_),xs,code) == P.source(_,xs,code) : S.Value}
  {==}

def Target.execution(xs,color,code,ptr,src,m):
  match color:
    case False{}:
      {==}
    case True{}:
      +code = code
      +xs = xs
      +n = S.count(code)
      +goal = P.source(Nat.is_eq(n,n),xs,code)
      %Equal.sym(Nat,Nat.add(n,1n),1n+n,H.increment(n)) :
        {machine(n,_,S.count(S.append(code,109n)),xs,code) == goal : S.Value}
      %Equal.sym(Nat,S.count(S.append(code,109n)),1n+n,H.length(code,109n)) :
        {machine(n,1n+n,_,xs,code) == goal : S.Value}
      aligned(n,xs,code)
