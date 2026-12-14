import Base
import ./PROOF.bend as User
import ./PathMachine.bend as M
import ./Target.bend as Target

def Target.execution(xs,a,p,d,h,m):
  M.execute(~User.advance,xs,a,p,d,h,m)
