import Base
import ./FlatScanEntry.bend as E
import ./FlatScanHits.bend as A
import ./FlatScanMemo.bend as Wm
import ./FlatScanMemoSource.bend as Q
import ./Goose.bend as G
import ./Capture.bend as C
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W
import ./ImageTypeRule.bend as X
import ./StorageGraph.bend as I
import ./TailRule.bend as K
import ./SizeClass.bend as D
import ./SizeReturn.bend as R

# Join the two observations while keeping the unselected continuations
# suspended. Neither path evaluates the miss when a code is present.
def join(+xs: K.Rows(),+ys: K.Rows(),+v: D.Class,+value: S.Value,+original: S.Value,
         target: {value == X.value(xs,X.Flagged{Nat.is_eq(D.size(v),1n),ys}) : S.Value},
         first: {original == Q.result(xs,ys,v) : S.Value}) ->
  {value == original : S.Value}:
  Equal.trans(S.Value,value,Q.result(xs,ys,v),original,target,
    Equal.sym(S.Value,original,Q.result(xs,ys,v),first))

def compiled(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,+v: D.Class,
             +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             +hit: {Q.cache(ys,S.bits64(id)) == Some{v} : Maybe<&2,D.Class>}) ->
  {W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  +inside = I.inside(S.bits64(id),ys,valid)
  +value = W.enter_scan(T.code(),E.params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,E.record(xs,ys),xs)
  +original = G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m})
  join(xs,ys,v,value,original,Wm.linked(a,xs,ys,id,m,v,valid,inside,hit),
    A.source(xs,ys,id,S.Modulo{m},v,valid,inside,{==},hit))
