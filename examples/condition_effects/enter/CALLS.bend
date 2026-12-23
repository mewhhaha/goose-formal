import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./GuardedStore.bend as K
import ./Safety.bend as Safety
import ./Semantics.bend as S

def Safety.calls(xs,serial,live,i,ok):
  +xs = xs
  +serial = serial
  +live = live
  +i = i
  +key = K.cell(xs,i,0n)
  +a = Nat.is_lt(i,S.rows(xs))
  +plain = G.eval(C.tree(),C.inputs(xs,serial,live,i),S.Exact{})
  %K.tested(a,key,S.rows(xs)) : {K.bounded(K.link(a,key),_,xs,serial,live,i) == plain : S.Value}
  K.allowed(a,Nat.is_lt(key,S.rows(xs)),key,xs,serial,live,i,K.ready(a,key,S.rows(xs),ok))
