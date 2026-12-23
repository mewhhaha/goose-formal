import Base
import ./ByteWord.bend as W
import ./LAWS.bend as Laws
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Target.bend as Target
import ./WordMachine.bend as M

def hit(+v: Nat, x: Nat) -> S.Value:
  W.out(Laws.signed(x),True{},S.sum(64n,v,4n))

def Target.execution(xs,pos,ptr,record,m):
  +v = S.bits64(pos)
  M.follow(o => User.after(o),x => hit(v,x),W.out(0n,False{},v),xs,v,m,{==},+x => {==},{==})
