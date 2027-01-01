import Base
import ./BitAdder.bend as D
import ./BitCarry.bend as Q
import ./BitMachine.bend as M
import ./BitRounds.bend as R
import ./Bits.bend as B
import ./CarryRounds.bend as A
import ./FloatFold.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

def sum(+k: Nat,+r: Nat,+x: Nat,limit: {k == 65n : Nat},
        fr: Z.Below(r,Z.weight(64n)),fx: Z.Below(x,Z.weight(64n))) ->
  {A.run(k,r,x) == S.word(S.sum(64n,r,x)) : S.Value}:
  %Equal.sym(Nat,k,65n,limit) : {A.run(_,r,x) == S.word(S.sum(64n,r,x)) : S.Value}
  Q.ordinary(r,x,fr,fx)

def reverse(+b: Nat,+x: S.Value,+y: S.Value) ->
  {S.choose(S.bit(Nat.is_eq(b,0n)),y,x) == S.choose(S.bit(Nat.is_ne(b,0n)),x,y) : S.Value}:
  match b:
    case 0n: {==}
    case 1n+i: {==}

# The lowered loop exits on equality with zero, and skips the inlined
# addition when the low bit is clear. The source takes opposite tests.
def step(+n: Nat,+x: Nat,+y: Nat,+r: Nat,+yes: S.Value,+no: S.Value,
         set: {yes == R.run(n,S.bits64(Z.twice(x)),B.half(y),S.sum(64n,r,x)) : S.Value},
         clear: {no == R.run(n,S.bits64(Z.twice(x)),B.half(y),r) : S.Value}) ->
  {S.choose(S.bit(Nat.is_eq(y,0n)),S.word(r),
     S.choose(S.bit(Nat.is_eq(B.masked(64n,y,1n),0n)),no,yes)) == R.run(1n+n,x,y,r) : S.Value}:
  +b = B.masked(64n,y,1n)
  +later = S.choose(S.bit(Nat.is_eq(b,0n)),no,yes)
  +more = S.choose(S.bit(Nat.is_ne(b,0n)),yes,no)
  +first = S.choose(S.bit(Nat.is_eq(y,0n)),S.word(r),later)
  +next = S.choose(S.bit(Nat.is_ne(y,0n)),later,S.word(r))
  %Equal.sym(S.Value,first,next,reverse(y,later,S.word(r))) : {_ == R.run(1n+n,x,y,r) : S.Value}
  %Equal.sym(S.Value,later,more,reverse(b,yes,no)) :
    {S.choose(S.bit(Nat.is_ne(y,0n)),_,S.word(r)) == R.run(1n+n,x,y,r) : S.Value}
  R.next(n,x,y,r,yes,no,set,clear)

def run(n: Nat,k: Nat,a: Nat,b: Nat,x: W.Slot,y: Nat,r: Nat,u: W.Slot,c: W.Slot,d: W.Slot,t: W.Slot,m: Nat) -> S.Value:
  M.outer(n,k,M.locals(a,b,x,y,r,u,c,d,t),m)

# After the first round, local 4 holds a delayed shift. Every add and
# every subsequent shift must use its already truncated 64-bit value.
def shifted(n: Nat,+k: Nat,+a: Nat,+b: Nat,+z: Nat,+y: Nat,+r: Nat,+u: W.Slot,+c: W.Slot,+d: W.Slot,+t: W.Slot,+m: Nat,
            +limit: {k == 65n : Nat},fit: Z.Below(r,Z.weight(64n)) & Z.Below(r,Z.weight(64n))) ->
  {run(n,k,a,b,W.Shifted64{z,1n},y,r,u,c,d,t,m) == R.run(n,W.shifted_value(z,1n),y,r) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      (here,later) = fit
      +x = W.shifted_value(z,1n)
      +q = S.sum(64n,r,x)
      +h = B.half(y)
      +s : W.Slot = W.Shifted64{z,1n}
      +yes = D.run(k,j,k,a,b,s,y,r,u,m,r,s,t)
      +no = run(j,k,a,b,W.Shifted64{x,1n},h,r,u,c,d,t,m)
      step(j,x,y,r,yes,no,
        D.shifted(k,j,k,a,b,s,y,r,u,m,r,z,t,q,R.run(j,W.shifted_value(x,1n),h,q),
          sum(k,r,x,limit,here,Q.from_low(64n,x,Z.twice(z),{==})),
          w => e => shifted(j,k,a,b,x,h,q,W.Long{q},W.Long{q},w,e,m,limit,F.repeat(q,Z.weight(64n),R.sum_fits(64n,r,x)))),
        shifted(j,k,a,b,x,h,r,u,c,d,t,m,limit,F.repeat(r,Z.weight(64n),later)))

def first(n: Nat,+k: Nat,+a: Nat,+b: Nat,+m: Nat,+limit: {k == 65n : Nat}) ->
  {run(n,k,S.bits64(a),S.bits64(b),W.Long{S.bits64(a)},S.bits64(b),0n,
        W.Unknown{},W.Unknown{},W.Unknown{},W.Unknown{},m) == R.run(n,S.bits64(a),S.bits64(b),0n) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      +x = S.bits64(a)
      +y = S.bits64(b)
      +q = S.sum(64n,0n,x)
      +h = B.half(y)
      +s : W.Slot = W.Long{x}
      +u : W.Slot = W.Unknown{}
      +yes = D.run(k,j,k,x,y,s,y,0n,u,m,0n,s,u)
      +no = run(j,k,x,y,W.Shifted64{x,1n},h,0n,u,u,u,u,m)
      step(j,x,y,0n,yes,no,
        D.first(k,j,k,x,y,x,y,0n,u,m,u,q,R.run(j,W.shifted_value(x,1n),h,q),
          sum(k,0n,x,limit,Unit{},Q.from_low(64n,x,a,{==})),
          w => e => shifted(j,k,x,y,x,h,q,W.Long{q},W.Long{q},w,e,m,limit,F.repeat(q,Z.weight(64n),R.sum_fits(64n,0n,x)))),
        shifted(j,k,x,y,x,h,0n,u,u,u,u,m,limit,(Unit{},Unit{})))
