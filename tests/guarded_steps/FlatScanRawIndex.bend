import Base
import ./CodeSplit.bend as A
import ./FlatScanPath.bend as P
import ./FlatScanRawMove.bend as J
import ./FlatScanRawTable.bend as H
import ./FlatScanTarget.bend as Q
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Wasm.bend as W

def key(xs: K.Rows(),j: Nat) -> Nat:
  D.wide(P.row(xs,j),10n)

def row(+a: R.ABI,+xs: K.Rows(),ls: W.Locals,+j: Nat) -> W.Locals:
  +base = H.frame(a,J.moved(a,xs,ls,j))
  +k = key(xs,j)
  W.SetAt{9n,W.Existing{k,W.RowData{180n,Q.types()},0n},W.SetAt{12n,W.Long{k},base}}

def test(+i: Nat,+len: Nat,f: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_ge(i,len),W.Trap{},Bool.pick(W.Flow,Nat.is_lt(i,len),f,W.Trap{}))

# The header length stays fixed while the memo contents change.
def locate(+im: W.Code,+fx: W.Code,+wd: W.Code,+fr: W.Code,+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),
           +ls: W.Locals,+m: Nat,+n: Nat,+j: Nat) ->
  {F.path(W.limited(A.take(25n,A.after(65n,Q.ops(im,fx,wd,fr)),W.End{}),
     R.start(H.frame(a,J.moved(a,xs,ls,j)),ys),m,n)) ==
   test(key(xs,j),S.rows(R.initial(a)),R.start(row(a,xs,ls,j),ys)) : W.Flow}:
  {==}

def choose(+cmp: Cmp,+f: W.Flow) ->
  {Bool.pick(W.Flow,Cmp.is_ge(cmp),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(cmp),f,W.Trap{})) ==
   Bool.pick(W.Flow,Cmp.is_lt(cmp),f,W.Trap{}) : W.Flow}:
  match cmp:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def current(+k: Nat,+len: Nat,+ys: K.Rows(),+f: W.Flow,same: {S.rows(ys) == len : Nat}) ->
  {test(k,len,f) == Bool.pick(W.Flow,Nat.is_lt(k,S.rows(ys)),f,W.Trap{}) : W.Flow}:
  %same : {test(k,_,f) == Bool.pick(W.Flow,Nat.is_lt(k,S.rows(ys)),f,W.Trap{}) : W.Flow}
  choose(Nat.cmp(k,S.rows(ys)),f)
