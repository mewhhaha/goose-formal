import Base
import ./BitmapPrefix.bend as P
import ./BitmapWasm.bend as M
import ./BitmapWrap.bend as R
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The budget selected by W.walk comes from the summary table. The first
# group is masked at the word after the one tested by the prefix.
def agreement(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat,+p: Nat,+a: Nat,+b: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,after,p,a,b),m,ys) == R.run(xs,ys,after) : S.Value}:
  +ls = T.inputs(xs,ys,after,p,a,b)
  +cell = R.next(S.bits64(after))
  +w = S.signed_shift(cell,6n)
  +g = S.signed_shift(R.next(w),6n)
  +v = R.mask(R.word(xs,w),cell)
  words = R.mask(R.word(ys,g),R.next(w))
  initial = P.initial(ls,M.record(xs,ys,p,a,b),cell,w,v)
  %M.simulate(1n+S.rows(ys),S.rows(ys),xs,ys,p,a,b,g,words,initial,m,True{}) :
    {W.walk(T.code(),ls,m,ys) == R.prefix(S.rows(xs),S.rows(ys),w,v,g,_) : S.Value}
  P.enter(xs,ys,after,p,a,b,m)
