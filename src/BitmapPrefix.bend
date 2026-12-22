import Base
import ./BitmapWrap.bend as R
import ./BitmapWasm.bend as M
import ./Iteration.bend as I
import ./LinkFrame.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# Keep every assignment before the group calculation, including the
# first tee of zero in the inlined all-ones computation and both reads
# of the data header. The first summary load follows these assignments.
def initial(ls: W.Locals,+r: W.Slot,cell: Nat,+w: Nat,v: Nat) -> W.Locals:
  +h = M.head(r,False{})
  first : W.Locals = W.SetAt{8n,h,W.SetAt{4n,W.Long{w},W.SetAt{3n,W.Long{cell},ls}}}
  mask : W.Locals = W.SetAt{5n,W.Limit{True{},0n},W.SetAt{5n,W.Long{0n},first}}
  data : W.Locals = W.SetAt{6n,F.base(r),W.SetAt{8n,h,mask}}
  W.SetAt{4n,W.Long{R.next(w)},W.SetAt{3n,W.Long{v},data}}

def prefix(+size: Nat,+groups: Nat,+w: Nat,+v: Nat,+g: Nat,more: S.Value) -> S.Value:
  M.test(Z.compare(w,size),Nat.cmp(w,size),1n,
    S.choose(S.bit(Nat.is_eq(v,0n)),M.test(Z.compare(g,groups),Nat.cmp(g,groups),0n,more),S.word(R.found(w,v))))

def start(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat,+p: Nat,+a: Nat,+b: Nat,m: Nat) -> S.Value:
  +r = M.record(xs,ys,p,a,b)
  +cell = R.next(S.bits64(after))
  +w = S.signed_shift(cell,6n)
  +g = S.signed_shift(R.next(w),6n)
  +v = R.mask(R.word(xs,w),cell)
  words = R.mask(R.word(ys,g),R.next(w))
  ls = initial(T.inputs(xs,ys,after,p,a,b),r,cell,w,v)
  M.run(1n+S.rows(ys),S.rows(ys),True{},r,g,words,ls,m)

# The optimized branches skip an early return on the inverted test.
# The data load has an explicit unsigned guard as well as the load's
# bounds check. The first summary load has just the latter.
def bridge(+size: Nat,+groups: Nat,+w: Nat,+v: Nat,+g: Nat,+more: S.Value) ->
  {prefix(size,groups,w,v,g,more) == R.prefix(size,groups,w,v,g,more) : S.Value}:
  +x = M.test(Z.compare(g,groups),Nat.cmp(g,groups),0n,more)
  +y = S.word(R.found(w,v))
  +lhs = prefix(size,groups,w,v,g,more)
  %M.guard(Z.compare(g,groups),Nat.cmp(g,groups),0n,more) :
    {lhs == R.read(w,size,S.choose(S.bit(Nat.is_ne(v,0n)),y,_)) : S.Value}
  %M.reverse(Nat.is_eq(v,0n),x,y) :
    {lhs == R.read(w,size,_) : S.Value}
  M.guard(Z.compare(w,size),Nat.cmp(w,size),1n,S.choose(S.bit(Nat.is_eq(v,0n)),x,y))

def result(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat,+p: Nat,+a: Nat,+b: Nat,m: Nat) -> S.Value:
  +cell = R.next(S.bits64(after))
  +w = S.signed_shift(cell,6n)
  +g = S.signed_shift(R.next(w),6n)
  R.prefix(S.rows(xs),S.rows(ys),w,R.mask(R.word(xs,w),cell),g,start(xs,ys,after,p,a,b,m))

def enter(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat,+p: Nat,+a: Nat,+b: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,after,p,a,b),m,ys) == result(xs,ys,after,p,a,b,m) : S.Value}:
  +r = M.record(xs,ys,p,a,b)
  +cell = R.next(S.bits64(after))
  +w = S.signed_shift(cell,6n)
  +g = S.signed_shift(R.next(w),6n)
  +v = R.mask(R.word(xs,w),cell)
  +words = R.mask(R.word(ys,g),R.next(w))
  +ls = initial(T.inputs(xs,ys,after,p,a,b),r,cell,w,v)
  +f = I.run(S.rows(ys),M.ops(),M.ready(True{},r,g,words,ls),m)
  +lhs = W.walk(T.code(),T.inputs(xs,ys,after,p,a,b),m,ys)
  %bridge(S.rows(xs),S.rows(ys),w,v,g,start(xs,ys,after,p,a,b,m)) :
    {lhs == _ : S.Value}
  %I.ended_with(f,m,1n+S.rows(ys)) :
    {lhs == prefix(S.rows(xs),S.rows(ys),w,v,g,M.finish(1n+S.rows(ys),_,m)) : S.Value}
  {==}
