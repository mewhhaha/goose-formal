import Base
import ./Signed.bend as Z
import ./Semantics.bend as S

# Compare the zero-extended header length with a signed request. A negative
# request can never force a push, including at the most negative i64.
def target(t: Z.Signed) -> Nat:
  match t:
    case Z.Negative{v}: 0n
    case Z.Nonnegative{v}: v

def less(n: Nat, t: Z.Signed) -> Bool:
  match t:
    case Z.Negative{v}: False{}
    case Z.Nonnegative{v}: Nat.is_lt(n,v)

def gap(n: Nat, m: Nat) -> Nat:
  match n m:
    case _ 0n: 0n
    case 0n 1n+y: 1n+y
    case 1n+x 1n+y: gap(x,y)

def zero(n: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n+x: False{}

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+x: x

def test(+n: Nat, +m: Nat) -> {zero(gap(n,m)) == Bool.not(Nat.is_lt(n,m)) : Bool}:
  match n m:
    case 0n 0n: {==}
    case 1n+x 0n: {==}
    case 0n 1n+y: {==}
    case 1n+x 1n+y: test(x,y)

def exit(+n: Nat, +t: Z.Signed) -> {zero(gap(n,target(t))) == Bool.not(less(n,t)) : Bool}:
  match n t:
    case 0n Z.Negative{v}: {==}
    case 1n+x Z.Negative{v}: {==}
    case 0n Z.Nonnegative{v}: test(0n,v)
    case 1n+x Z.Nonnegative{v}: test(1n+x,v)

def advance(+n: Nat, +m: Nat) -> {pred(gap(n,m)) == gap(1n+n,m) : Nat}:
  match n m:
    case 0n 0n: {==}
    case 1n+x 0n: {==}
    case 0n 1n+0n: {==}
    case 0n 1n+1n+y: {==}
    case 1n+x 1n+y: advance(x,y)

type Outcome is Data:
  Published{length: Nat, cursor: Nat, bytes: List<&2,Nat>, remaining: Nat}
  Exhausted{}

# Source specification. Append exactly the shortfall, with a byte cursor
# measured from any initial address and capacity measured in whole slots.
def fill(k: Nat, +p: List<&2,Nat>, n: Nat, c: Nat, xs: List<&2,Nat>, spare: Nat) -> Outcome:
  match k:
    case 0n: Published{n,c,xs,spare}
    case 1n+j:
      match spare:
        case 0n: Exhausted{}
        case 1n+r: fill(j,p,1n+n,Nat.add(c,S.count(p)),S.concat(xs,p),r)

# Normalized Wasm loop. Evaluate the exit branch before testing pool space.
def branch(spare: Nat, stop: Bool, +p: List<&2,Nat>, +n: Nat, +t: Z.Signed, c: Nat, xs: List<&2,Nat>) -> Outcome:
  match spare stop:
    case 0n True{}: Published{n,c,xs,0n}
    case 0n False{}: Exhausted{}
    case 1n+r True{}: Published{n,c,xs,1n+r}
    case 1n+r False{}:
      branch(r,Bool.not(less(1n+n,t)),p,1n+n,t,Nat.add(c,S.count(p)),S.concat(xs,p))

def run(+p: List<&2,Nat>, +n: Nat, +t: Z.Signed, c: Nat, xs: List<&2,Nat>, spare: Nat) -> Outcome:
  branch(spare,Bool.not(less(n,t)),p,n,t,c,xs)

def count_after(+k: Nat, +n: Nat, +t: Z.Signed, same: {k == gap(n,target(t)) : Nat}) ->
  {pred(k) == gap(1n+n,target(t)) : Nat}:
  %Equal.sym(Nat,k,gap(n,target(t)),same) : {pred(_) == gap(1n+n,target(t)) : Nat}
  advance(n,target(t))

def guard(+k: Nat, +n: Nat, +t: Z.Signed, same: {k == gap(n,target(t)) : Nat}) ->
  {zero(k) == Bool.not(less(n,t)) : Bool}:
  %Equal.sym(Nat,k,gap(n,target(t)),same) : {zero(_) == Bool.not(less(n,t)) : Bool}
  exit(n,t)

def steps(+k: Nat, +p: List<&2,Nat>, +n: Nat, +t: Z.Signed, +c: Nat, +xs: List<&2,Nat>, +r: Nat,
          +same: {k == gap(n,target(t)) : Nat}) ->
  {fill(k,p,n,c,xs,r) == run(p,n,t,c,xs,r) : Outcome}:
  match k r:
    case 0n 0n:
      %guard(0n,n,t,same) : {fill(0n,p,n,c,xs,0n) == branch(0n,_,p,n,t,c,xs) : Outcome}
      {==}
    case 0n 1n+s:
      %guard(0n,n,t,same) : {fill(0n,p,n,c,xs,1n+s) == branch(1n+s,_,p,n,t,c,xs) : Outcome}
      {==}
    case 1n+j 0n:
      %guard(1n+j,n,t,same) : {fill(1n+j,p,n,c,xs,0n) == branch(0n,_,p,n,t,c,xs) : Outcome}
      {==}
    case 1n+j 1n+s:
      %guard(1n+j,n,t,same) : {fill(1n+j,p,n,c,xs,1n+s) == branch(1n+s,_,p,n,t,c,xs) : Outcome}
      steps(j,p,1n+n,t,Nat.add(c,S.count(p)),S.concat(xs,p),s,count_after(1n+j,n,t,same))

def Agreement(+source: List<&2,Nat>, +machine: List<&2,Nat>) -> Type:
  @+n:Nat -> @+t:Z.Signed -> @+c:Nat -> @+xs:List<&2,Nat> -> @+r:Nat ->
  {fill(gap(n,target(t)),source,n,c,xs,r) == run(machine,n,t,c,xs,r) : Outcome}

law resize:
  for +p: List<&2,Nat>
  Agreement(p,p)

def resize(p):
  +p = p
  +n => +t => +c => +xs => +r => steps(gap(n,target(t)),p,n,t,c,xs,r,{==})
