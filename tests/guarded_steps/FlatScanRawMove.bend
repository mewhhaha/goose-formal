import Base
import ./CodeSplit.bend as A
import ./FlatScanPath.bend as P
import ./FlatScanRawBound.bend as B
import ./FlatScanTarget.bend as Q
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def moved(+a: R.ABI,+xs: K.Rows(),ls: W.Locals,+j: Nat) -> W.Locals:
  +ptr = W.row_pointer(R.addr(a,1n),64n,Q.nodes(),xs,S.link(True{},j))
  +next = S.cell(P.row(xs,j),6n)
  W.SetAt{5n,W.Full32{next},W.SetAt{9n,ptr,B.checked(a,xs,ls,j)}}

# Save the next link from the current node before visiting its type.
def advance(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
            +ls: W.Locals,+m: Nat,+n: Nat,+j: Nat) ->
  {F.path(W.limited(A.take(18n,A.after(29n,Q.ops(im,fx,wd,fr)),W.End{}),R.start(B.checked(a,xs,ls,j),ys),m,n)) ==
   Bool.pick(W.Flow,Nat.is_lt(S.link(True{},j),S.rows(xs)),R.start(moved(a,xs,ls,j),ys),W.Trap{}) : W.Flow}:
  {==}
