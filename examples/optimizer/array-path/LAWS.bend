import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./ArrayPath.bend as A

# The result holds the returned flag and the three path fields after the
# call. The path's symbol on entry (a) never affects either of them.
law path:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +zs: List<&2,List<&2,Nat>>
  for +fs: List<&2,List<&2,Nat>>
  for +a: Nat
  for +b: Nat
  for +c: Bool
  for +i: Nat
  {M.run(xs,ys,zs,fs,a,b,c,i) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}
