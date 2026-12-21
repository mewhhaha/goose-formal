import Base
import ./BitmapSafety.bend as B
import ./BitmapSource.bend as P
import ./BitmapSpec.bend as F
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat) ->
  {M.run(xs,ys,after) == G.eval(C.tree(),C.inputs(xs,ys,after),S.Exact{}) : S.Value}:
  P.translation(xs,ys,after)

def L.next_cell(xs,ys,after,ok):
  B.exact(xs,ys,after,ok)

def Safety.total(xs,ys,after,ok):
  +xs = xs
  +ys = ys
  +after = after
  (F.next(xs,ys,S.bits64(after)),L.next_cell(xs,ys,after,ok))

def Safety.satisfiable():
  ([],[],0n,{==})
