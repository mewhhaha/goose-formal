import Base
import ./Bits.bend as B
import ./BitCarry.bend as A
import ./BitRounds.bend as T
import ./FloatFold.bend as F
import ./Model.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z

def state(n: Nat,a: Nat,b: Nat,x: Nat,y: Nat,r: Nat) -> S.Value:
  M.loop0_0(n,S.word(a),S.word(b),S.word(x),S.word(y),S.word(r))

def after(n: Nat,a: Nat,b: Nat,x: Nat,y: Nat,v: S.Value) -> S.Value:
  S.bind(v,+r => M.loop0_0(n,S.word(a),S.word(b),S.word64(Z.twice(x)),S.word(B.half(y)),r))

def both(+r: Nat,fit: Z.Below(r,Z.weight(64n))) -> Z.Below(r,Z.weight(64n)) & Z.Below(r,Z.weight(64n)):
  F.repeat(r,Z.weight(64n),fit)

# The call operands are narrowed to 64 bits. Both loop-carried values
# already fit, including the result of every inlined addition.
def model(n: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+r: Nat,fx: Z.Below(x,Z.weight(64n)),fr: Z.Below(r,Z.weight(64n)) & Z.Below(r,Z.weight(64n))) ->
  {state(n,a,b,x,y,r) == T.run(n,x,y,r) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      (here,later) = fr
      +u = S.sum(64n,r,x)
      +v = M.callee0(S.word64(r),S.word64(x))
      +d = Z.twice(x)
      +z = B.low(64n,d)
      +t = B.half(y)
      T.next(j,x,y,r,after(j,a,b,x,y,v),state(j,a,b,z,t,r),
        %Equal.sym(S.Value,v,S.word(u),A.added(r,x,here,fx)) :
          {after(j,a,b,x,y,_) == T.run(j,z,t,u) : S.Value}
        model(j,a,b,z,t,u,B.low_fits(64n,d),both(u,T.sum_fits(64n,r,x))),
        model(j,a,b,z,t,r,B.low_fits(64n,d),both(r,later)))

def fits(+x: Nat) -> Z.Below(S.bits64(x),Z.weight(64n)):
  A.from_low(64n,S.bits64(x),x,{==})

def start(+a: Nat,+b: Nat) ->
  {M.run(a,b) == T.run(65n,S.bits64(a),S.bits64(b),0n) : S.Value}:
  +x = S.bits64(a)
  +y = S.bits64(b)
  +n = S.after_known(x,65n)
  %A.count(x,65n) : {M.run(a,b) == T.run(_,x,y,0n) : S.Value}
  model(n,x,y,x,y,0n,fits(a),(Unit{},Unit{}))
