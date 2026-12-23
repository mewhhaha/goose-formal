import Base
import ./ByteWord.bend as W
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./WordMachine.bend as M

# The emitted test skips the second comparison after a failed first one.
def hit(+v: Nat, +low: Nat, +high: Nat, +x: Nat) -> S.Value:
  +at = S.sum(64n,v,4n)
  S.choose(S.bit(Cmp.is_ge(Z.compare(x,low))),W.out(x,Cmp.is_le(Z.compare(x,high)),at),W.out(x,False{},at))

def split(+x: Nat, +at: Nat, +a: Bool, +b: Bool) ->
  {S.choose(S.bit(a),W.out(x,b,at),W.out(x,False{},at)) ==
    S.apply(~S.pair,S.apply(~S.pair,S.word(x),S.choose(S.bit(a),S.bit(b),S.bit(False{}))),S.word(at)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def Target.execution(xs,pos,min,max,ptr,record,m):
  +v = S.bits64(pos)
  +low = S.bits64(min)
  +high = S.bits64(max)
  M.follow(o => User.after(o,low,high),x => hit(v,low,high,x),W.out(0n,False{},v),xs,v,m,{==},
    +x => split(x,S.sum(64n,v,4n),Cmp.is_ge(Z.compare(x,low)),Cmp.is_le(Z.compare(x,high))),{==})
