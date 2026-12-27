import Base
import ./Capture.bend as C
import ./FlatScanArmCount.bend as T
import ./FlatScanArmRegion.bend as A
import ./FlatScanArmWrite.bend as L
import ./FlatScanBadDeclaration.bend as Y
import ./FlatScanFold.bend as F
import ./FlatScanMemoSource.bend as Q
import ./FlatScanPlain.bend as P
import ./FlatScanPlainCases.bend as J
import ./FlatScanPlainWrap.bend as B
import ./FlatScanRegion.bend as R
import ./FlatScanRule.bend as Z
import ./FlatScanSize.bend as V
import ./FlatScanSkip.bend as U
import ./FlatScanWrap.bend as W
import ./FlatScanWrapped.bend as H
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageGraph.bend as I
import ./TailRule.bend as K

# The final receiver comes from the walk. It can include writes from
# several reference queries, even when a later field breaks the loop.
def scan(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,+a: Z.Action,+x: G.Expr,
         go: {G.execute(x,R.base(xs,ys,zs,id),S.Modulo{m}) ==
               F.value(False{},xs,a) : S.Value},
         present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
         held: T.Kept(S.rows(zs),a)) ->
  {G.execute(U.rest(x,C.body10()),G.Bind{28n,P.yes(xs,zs),V.base(xs,ys,id)},S.Modulo{m}) ==
    X.value(xs,Z.finish(S.bits64(id),a)) : S.Value}:
  +i = S.bits64(id)
  P.route(xs,ys,zs,id,x,C.body10(),S.Modulo{m},F.value(False{},xs,a),X.value(xs,Z.finish(i,a)),
    go,L.stored(xs,ys,zs,id,m,a,present,held))

def captured(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,
             +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             +inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             +present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
             miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
             eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
             +result: {X.classify(xs,ys,S.bits64(id),S.Modulo{m}) == D.Sized{D.Class1{},zs} : D.Reply},
             +a: Z.Action,
             go: {G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),S.Modulo{m}) == F.value(False{},xs,a) : S.Value},
             held: T.Kept(S.rows(zs),a)) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) ==
   X.value(xs,Z.finish(S.bits64(id),a)) : S.Value}:
  +p : S.Policy = S.Modulo{m}
  +i = S.bits64(id)
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),p)
  +out = X.value(xs,Z.finish(i,a))
  +query = V.site(xs,ys,id)
  +x = R.selected(xs,ys,id)
  +next = U.rest(x,C.body10())
  +size = Equal.trans(S.Value,G.execute(query,V.base(xs,ys,id),p),W.read(xs,ys,id,m),P.yes(xs,zs),
    W.size(xs,ys,id,m),B.positive(xs,ys,zs,id,m,inside,eight,result))
  %Equal.sym(S.Value,v,Q.miss(xs,ys,id,p,C.tree()),
    U.missing(xs,ys,v,Q.miss(xs,ys,id,p,C.tree()),Q.captured(xs,ys,id,p,None{},valid,inside,{==},miss))) : {_ == out : S.Value}
  U.before(xs,ys,id,U.frame(query,next),out,p,C.tree(),U.prepared(xs,ys,id),
    P.frame(xs,ys,zs,id,p,query,next,out,size,scan(xs,ys,zs,id,m,a,x,go,present,held)))

def observed(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,
             +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
             +eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
             +result: {X.classify(xs,ys,S.bits64(id),S.Modulo{m}) == D.Sized{D.Class1{},zs} : D.Reply},
             +a: Z.Action,
             +present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
             rule: {Z.after(H.mode(m),xs,S.bits64(id),D.Sized{D.Class1{},zs}) == Z.finish(S.bits64(id),a) : X.Reply},
             go: {G.execute(R.selected(xs,ys,id),R.base(xs,ys,zs,id),S.Modulo{m}) == F.value(False{},xs,a) : S.Value},
             held: T.Kept(S.rows(zs),a)) ->
  {X.value(xs,Z.run(H.mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  +i = S.bits64(id)
  +out = Z.finish(i,a)
  +inside = I.inside(i,ys,valid)
  +next = Z.after(H.mode(m),xs,i,D.Sized{D.Class1{},zs})
  H.complete(xs,ys,id,m,out,valid,inside,miss,
    Equal.trans(X.Reply,Z.miss(H.mode(m),xs,ys,i),next,out,
      H.classified(xs,ys,zs,i,m,D.Class1{},eight,result),rule),
    captured(xs,ys,zs,id,m,valid,inside,present,miss,eight,result,a,go,held))

# Validate the declaration against the post-size rows. An absent
# declaration faults before the field budget is consumed.
def scanned(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,
            +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
            +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
            +eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
            +result: {X.classify(xs,ys,S.bits64(id),S.Modulo{m}) == D.Sized{D.Class1{},zs} : D.Reply}) ->
  {X.value(xs,Z.run(H.mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  +i = S.bits64(id)
  +inside = I.inside(i,ys,valid)
  +present = H.still(xs,ys,zs,i,m,D.Class1{},inside,result)
  +len = P.current(xs,ys,zs,i,S.Modulo{m},D.Class1{},result)
  +a = Z.walk(1n+S.rows(xs),H.mode(m),xs,zs,R.first(xs,zs,i),False{})
  J.split({X.value(xs,Z.run(H.mode(m),xs,ys,i)) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value},
    Nat.is_lt(R.declaration(zs,i),S.rows(xs)),
    actual =>
      +ok : {Nat.is_lt(R.declaration(zs,i),S.rows(xs)) == True{} : Bool} = actual
      observed(xs,ys,zs,id,m,valid,miss,eight,result,a,present,H.scan(xs,zs,i,m,present,ok),
        A.bridge(xs,ys,zs,id,H.mode(m),S.Modulo{m},{==},len,present,ok,{==}),
        T.walk(1n+S.rows(xs),H.mode(m),xs)(zs,R.first(xs,zs,i),False{})),
    missing =>
      +bad : {Nat.is_lt(R.declaration(zs,i),S.rows(xs)) == False{} : Bool} = missing
      observed(xs,ys,zs,id,m,valid,miss,eight,result,Z.Fault{},present,
        Y.rule(H.mode(m),xs,zs,i,present,bad),
        Y.source(xs,ys,zs,id,S.Modulo{m},Y.cursor(xs,zs,i,present,bad)),Unit{}))
