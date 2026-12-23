import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MarkTwice.bend as W
import ./Safety.bend as Safety
import ./Semantics.bend as S

def Safety.calls(xs,ys,i,j,ok):
  +xs = xs
  +ys = ys
  +i = i
  +j = j
  W.facts({W.checked(xs,ys,i,j) == G.eval(C.tree(),C.inputs(xs,ys,i,j),S.Exact{}) : S.Value},S.descending(ys,0n,0n,False{}),
    S.descending(xs,0n,1n,False{}),Nat.is_le(S.rows(ys),S.rows(xs)),Nat.is_lt(i,S.rows(ys)),Nat.is_lt(j,S.rows(ys)),ok,
    a => b => c => d => e => W.guarded(xs,ys,i,j,a,b,c,d,e))
