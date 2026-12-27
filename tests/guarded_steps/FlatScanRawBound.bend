import Base
import ./CodeSplit.bend as A
import ./FlatScanRawCut.bend as C
import ./FlatScanTarget.bend as Q
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def checked(a: R.ABI,xs: K.Rows(),ls: W.Locals,j: Nat) -> W.Locals:
  W.SetAt{12n,W.Long{S.link(True{},j)},C.links(a,xs,ls)}

def test(c: W.Code,ls: W.Locals,ys: K.Rows(),m: Nat,n: Nat,j: W.Slot) -> W.Flow:
  W.limited(A.take(7n,A.after(22n,c),W.End{}),W.push(j,ls,W.EmptyStack{},R.state(ys)),m,n)

def bound(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
          +ls: W.Locals,+m: Nat,+n: Nat,+j: Nat,cursor: {W.get(ls,5n) == W.Full32{j} : W.Slot}) ->
  {F.path(W.limited(A.take(8n,A.after(21n,Q.ops(im,fx,wd,fr)),W.End{}),R.start(C.links(a,xs,ls),ys),m,n)) ==
   Bool.pick(W.Flow,Nat.is_ge(S.link(True{},j),S.rows(xs)),W.Trap{},R.start(checked(a,xs,ls,j),ys)) : W.Flow}:
  +c = Q.ops(im,fx,wd,fr)
  +out = R.start(checked(a,xs,ls,j),ys)
  %Equal.sym(W.Slot,W.get(ls,5n),W.Full32{j},cursor) :
    {F.path(test(c,C.links(a,xs,ls),ys,m,n,_)) ==
     Bool.pick(W.Flow,Nat.is_ge(S.link(True{},j),S.rows(xs)),W.Trap{},out) : W.Flow}
  {==}
