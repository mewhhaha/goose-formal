import Base
import ./Bits.bend as Bits
import ./ByteWord.bend as W
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Target.bend as Target
import ./WordMachine.bend as M

def word(+w: Nat, x: Nat, y: Nat) -> S.Value:
  W.out(Bits.join(32n,x,y),True{},S.sum(64n,w,4n))

# The second read starts at the position stored by the first.
def next(+xs: List<&2, Nat>, +v: Nat, +x: Nat) -> S.Value:
  +w = S.sum(64n,v,4n)
  M.inlined(xs,w,y => word(w,x,y),W.out(0n,False{},w))

def high(+xs: List<&2, Nat>, +w: Nat, +x: Nat, +m: Nat) ->
  {M.inlined(xs,w,y => word(w,x,y),W.out(0n,False{},w)) ==
    User.last(S.Modulo{m},S.word(x),M.modeled(xs,w,m)) : S.Value}:
  M.follow(o => User.last(S.Modulo{m},S.word(x),o),y => word(w,x,y),W.out(0n,False{},w),xs,w,m,{==},+y => {==},{==})

def Target.execution(xs,pos,ptr,record,m):
  +xs = xs
  +m = m
  +v = S.bits64(pos)
  M.follow(o => User.after(S.Modulo{m},xs,o),x => next(xs,v,x),W.out(0n,False{},v),xs,v,m,{==},
    +x => high(xs,S.sum(64n,v,4n),x,m),{==})
