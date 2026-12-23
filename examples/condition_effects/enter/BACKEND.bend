import Base
import ./GuardedStore.bend as K
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,serial,live,i,r0,r1,d,h,m):
  +xs = xs
  +serial = serial
  +live = live
  +i = i
  K.executed(xs,serial,live,i,S.Modulo{m})
