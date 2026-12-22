import Base
import ./ImageTypeRule.bend as X
import ./RegionGraph.bend as G
import ./RegionRows.bend as M
import ./Semantics.bend as S
import ./SizeFrame.bend as F

# Both levels of the image query preserve the exact width charge,
# including the case where either level discards a stale tag.
def cached(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +b: Bool,+zs: List<&2,List<&2,Nat>>,+j: Nat,
           done: {X.run(S.Exact{},xs,ys,i) == X.Flagged{b,zs} : X.Reply}) ->
  {G.cached(zs,j) == G.cached(ys,j) : Nat}:
  %done : M.ImageHeld(F.Width{j},G.cached(ys,j),_)
  M.observe(F.Width{j},S.Exact{},xs,ys,i,{==})
