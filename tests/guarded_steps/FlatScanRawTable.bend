import Base
import ./CodeSplit.bend as A
import ./FlatScanPath.bend as P
import ./FlatScanRawCut.bend as C
import ./FlatScanTarget.bend as Q
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def frame(+a: R.ABI,ls: W.Locals) -> W.Locals:
  +rows = P.table(a)
  W.SetAt{11n,rows,W.SetAt{10n,W.Header{R.addr(a,4n),rows},ls}}

def front() -> W.Code:
  A.take(16n,A.after(49n,Q.ops(W.End{},W.End{},W.End{},W.End{})),W.End{})

def shape(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code) ->
  {A.take(17n,A.after(48n,Q.ops(im,fx,wd,fr)),W.End{}) == W.Step{W.Get{0n},front()} : W.Code}:
  {==}

def loaded(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+n: Nat) ->
  {F.path(W.limited(front(),W.push(P.owner(a,xs),ls,W.EmptyStack{},R.state(ys)),m,n)) ==
   R.start(frame(a,ls),ys) : W.Flow}:
  {==}

# The owner and table descriptor are stable across iterations. The
# table contents used by the loads always come from the current state.
def table(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
          +ls: W.Locals,+m: Nat,+n: Nat,owner: {W.get(ls,0n) == P.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(A.take(17n,A.after(48n,Q.ops(im,fx,wd,fr)),W.End{}),R.start(ls,ys),m,n)) ==
   R.start(frame(a,ls),ys) : W.Flow}:
  +c = Q.ops(im,fx,wd,fr)
  +out = R.start(frame(a,ls),ys)
  %Equal.sym(W.Code,A.take(17n,A.after(48n,c),W.End{}),W.Step{W.Get{0n},front()},shape(im,fx,wd,fr)) :
    {F.path(W.limited(_,R.start(ls,ys),m,n)) == out : W.Flow}
  C.read(front(),ls,ys,m,n,P.owner(a,xs),out,owner,loaded(a,xs,ys,ls,m,n))
