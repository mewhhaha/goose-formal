import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./IndexKey.bend as K

# The result holds the returned flag and the three key fields after the
# call. The key's symbol on entry (a) never affects either of them.
law key:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +zs: List<&2,List<&2,Nat>>
  for +fs: List<&2,List<&2,Nat>>
  for +a: Nat
  for +b: Nat
  for +c: Bool
  for +i: Nat
  {M.run(xs,ys,zs,fs,a,b,c,i) == K.result(xs,ys,zs,fs,b,c,i) : S.Value}
