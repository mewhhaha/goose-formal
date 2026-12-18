import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Positive.bend as P
import ./Residue.bend as R
import ./SignedOrder.bend as O
import ./RowMatch.bend as F

def compare(signed: Bool, +i: Nat, +limit: Nat) -> Cmp:
  Bool.pick(Cmp,signed,Z.compare(i,limit),Nat.cmp(i,limit))

def gate(order: Cmp, inside: Bool, q: F.Query, body: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(order)),S.within(inside,body),S.Good{F.fallback(q)})

def enter(signed: Bool, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +q: F.Query, tail: S.Value) -> S.Value:
  gate(compare(signed,i,limit),Nat.is_lt(i,S.rows(xs)),q,F.decide(q,S.row_at(xs,i),tail))

def increment(p: S.Policy, i: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},p,S.word(i),S.word(1n))

def next(i: Nat) -> Nat:
  S.sum(64n,i,1n)

# The last unit of fuel is available for the exit test. Each read
# has its own bounds check even when the declared count differs.
def run(n: Nat, +p: S.Policy, +signed: Bool, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +q: F.Query) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k: enter(signed,i,limit,xs,q,S.seq(increment(p,i),run(k,p,signed,next(i),limit,xs,q)))

def enough(+n: Nat, +i: Nat, limit: Nat) -> Type:
  Z.Below(limit,1n+Nat.add(n,i))

def admitted(+limit: Nat, xs: List<&2,List<&2,Nat>>) -> Type:
  Z.Below(limit,Z.weight(63n)) & Z.Below(limit,1n+S.rows(xs))

def clear(+k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(k))) -> {Z.high(k,x) == False{} : Bool}:
  +m = Z.weight(k)
  %Equal.sym(Bool,Z.high(k,x),Nat.is_ge(x,m),Z.sign_threshold(k,x)) : {_ == False{} : Bool}
    %Equal.sym(Cmp,Nat.cmp(x,m),LT{},O.less(x,m,fit)) : {Cmp.is_ge(_) == False{} : Bool} {==}

def same(signed: Bool, +i: Nat, +limit: Nat, a: Z.Below(i,Z.weight(63n)), b: Z.Below(limit,Z.weight(63n))) ->
  {compare(signed,i,limit) == Nat.cmp(i,limit) : Cmp}:
  match signed:
    case True{}:
      %Equal.sym(Bool,Z.high(63n,i),False{},clear(63n,i,a)) :
        {Z.order(_,Z.high(63n,limit),i,limit) == Nat.cmp(i,limit) : Cmp}
      %Equal.sym(Bool,Z.high(63n,limit),False{},clear(63n,limit,b)) :
        {Z.order(False{},_,i,limit) == Nat.cmp(i,limit) : Cmp} {==}
    case False{}: {==}

def incremented(+i: Nat, fit: Z.Below(1n+i,Z.weight(63n))) -> {next(i) == 1n+i : Nat}:
  %A.swap(i,1n) : {next(i) == _ : Nat}
  P.residue(64n,i,1n,P.extend(63n,Nat.add(i,1n),
    %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) : Z.Below(_,Z.weight(63n)) fit))

def forward(+n: Nat, +i: Nat, +limit: Nat, room: enough(1n+n,i,limit)) ->
  enough(n,1n+i,limit):
  %Equal.sym(Nat,Nat.add(n,1n+i),1n+Nat.add(n,i),A.right_succ(n,i)) : Z.Below(limit,1n+_) room

def start(+n: Nat, +i: Nat) -> enough(n,i,n):
  %Equal.sym(Nat,Nat.add(n,i),Nat.add(i,n),A.swap(n,i)) : Z.Below(n,1n+_)
    %A.right_succ(i,n) : Z.Below(n,_)
      %Equal.sym(Nat,Nat.add(i,1n+n),Nat.add(1n+n,i),A.swap(i,1n+n)) : Z.Below(n,_)
        A.room(n,1n+n,i,R.self(n))

def impossible(i: Nat, limit: Nat, small: Z.Below(i,limit), room: enough(0n,i,limit)) -> Empty:
  match i limit:
    case _ 0n: match small:
    case 0n 1n+ +j: B.impossible(j,room)
    case 1n+a 1n+b: impossible(a,b,small,room)
