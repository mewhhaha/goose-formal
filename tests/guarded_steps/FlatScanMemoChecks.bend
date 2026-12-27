import Base
import ./FlatScanEntry.bend as E
import ./FlatScanMemo.bend as Wm
import ./FlatScanMemoSource.bend as Q
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W
import ./ImageTypeRule.bend as X
import ./StorageGraph.bend as I
import ./TailRule.bend as K
import ./SizeClass.bend as D
import ./SizeReturn.bend as R

# Eliminate an unselected miss before instantiating the actual
# continuation, keeping the capture and model bodies suspended.
def cached(+xs: K.Rows(),+ys: K.Rows(),+v: D.Class,+out: S.Value,+miss: S.Value,
           proof: {out == Q.answer(xs,ys,Some{v},miss) : S.Value}) ->
  {out == Q.result(xs,ys,v) : S.Value}:
  proof

def source(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,+v: D.Class,
           valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
           inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
           fits: {D.valid_key(p,S.bits64(id)) == True{} : Bool},
           hit: {Q.cache(ys,S.bits64(id)) == Some{v} : Maybe<&2,D.Class>}) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),p) == Q.result(xs,ys,v) : S.Value}:
  cached(xs,ys,v,G.eval(C.tree(),C.inputs(xs,ys,id),p),Q.miss(xs,ys,id,p,C.tree()),
    Q.captured(xs,ys,id,p,Some{v},valid,inside,fits,hit))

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
    source(xs,ys,id,S.Modulo{m},v,valid,inside,{==},hit))

def lowered(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+v: D.Class,
            +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
            +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
            +hit: {Q.cache(ys,S.bits64(id)) == Some{v} : Maybe<&2,D.Class>}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +inside = I.inside(S.bits64(id),ys,valid)
  +original = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  Equal.trans(S.Value,M.run(xs,ys,id),Q.result(xs,ys,v),original,
    cached(xs,ys,v,M.run(xs,ys,id),E.miss(E.record(xs,ys),S.word64(id)),
      Q.model(xs,ys,id,Some{v},valid,inside,fits,hit)),
    Equal.sym(S.Value,original,Q.result(xs,ys,v),source(xs,ys,id,S.Exact{},v,valid,inside,fits,hit)))

def checked(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+v: D.Class,
            +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
            +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
            +hit: {Q.cache(ys,S.bits64(id)) == Some{v} : Maybe<&2,D.Class>}) ->
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +inside = I.inside(S.bits64(id),ys,valid)
  +original = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +value = X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id)))
  Equal.trans(S.Value,value,Q.result(xs,ys,v),original,
    cached(xs,ys,v,value,X.value(xs,Z.miss(K.Checked{},xs,ys,S.bits64(id))),
      Q.rule(K.Checked{},xs,ys,S.bits64(id),Some{v},valid,inside,fits,hit)),
    Equal.sym(S.Value,original,Q.result(xs,ys,v),source(xs,ys,id,S.Exact{},v,valid,inside,fits,hit)))
