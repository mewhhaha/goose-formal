import Base
import ./Target.bend as T
import ./Goose.bend as G
import ./Capture.bend as C
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SizeReturn.bend as R
import ./SelectedFlow.bend as F
import ./FlatScanCached.bend as A
import ./FlatScanBudget.bend as B
import ./FlatScanReach.bend as H
import ./FlatScanRawLink.bend as J
import ./FlatScanEntry.bend as E
import ./FlatScanMemoChecks.bend as V
import ./FlatScanWrapped.bend as L
import ./SizeClass.bend as Y
import ./FlatScanRule.bend as Z
import ./ImageTypeRule.bend as X
import ./TailRule.bend as K

# Out-of-range keys never inspect the memo or enter the size graph.
def outside(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,
            +out: {X.outside(S.bits64(id),ys) == True{} : Bool}) ->
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),p) : S.Value}:
  +source = G.eval(C.tree(),C.inputs(xs,ys,id),p)
  Equal.trans(S.Value,X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))),E.rejected(xs,ys),source,
    E.rule(K.Checked{},xs,ys,S.bits64(id),out),
    Equal.sym(S.Value,source,E.rejected(xs,ys),E.captured(xs,ys,id,p,out)))

# Check that the edited comparison actually falls through to the
# getter at the boundary, with the original receiver and header.
def past_end(+a: R.ABI,+m: Nat) ->
  {F.path(W.limited(A.first(T.calleepast()),R.start(E.params(a,[],[],0n),[]),m,1n)) ==
   W.Jump{0n,E.bound(E.params(a,[],[],0n)),R.state([])} : W.Flow}:
  {==}

# Instantiate the general proof with the concrete struct in the
# cached fixture for arbitrary ABI addresses and wrapping policy.
def warm(+a: R.ABI,+m: Nat) ->
  {W.enter_scan(T.code(),E.params(a,[],A.rows(),0n),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),A.rows(),5n,E.record([],A.rows()),[]) == G.eval(C.tree(),C.inputs([],A.rows(),0n),S.Modulo{m}) : S.Value}:
  V.compiled(a,[],A.rows(),0n,m,Y.Class1{},{==},{==})
