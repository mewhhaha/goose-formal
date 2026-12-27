import Base
import ./Capture.bend as C
import ./FlatScanEntry.bend as E
import ./FlatScanMemoSource.bend as Q
import ./FlatScanRule.bend as Z
import ./FlatScanSkip.bend as U
import ./FlatScanWrite.bend as W
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeGraph.bend as J
import ./StorageGraph.bend as I
import ./TailRule.bend as K

# A false size decision writes false to the latest rows. The caller
# may have populated new size entries while evaluating the guard.
def publish(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
            +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
            +inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
            +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
            +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
            +skip: {E.size(E.record(xs,ys),S.word64(id)) == U.no(xs,zs) : S.Value}) ->
  {M.run(xs,ys,id) == X.value(xs,Z.write(zs,S.bits64(id),False{})) : S.Value}:
  +i = S.bits64(id)
  +model = E.miss(E.record(xs,ys),S.word64(id))
  +out = X.value(xs,Z.write(zs,i,False{}))
  %Equal.sym(S.Value,M.run(xs,ys,id),model,
    U.missing(xs,ys,M.run(xs,ys,id),model,Q.model(xs,ys,id,None{},valid,inside,fits,miss))) : {_ == out : S.Value}
  %Equal.sym(S.Value,model,U.save(xs,zs,id),U.generated(xs,ys,zs,id,skip)) : {_ == out : S.Value}
  W.commit(xs,zs,i,False{},fits)

def complete(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
             +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             +inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
             +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
             +skip: {E.size(E.record(xs,ys),S.word64(id)) == U.no(xs,zs) : S.Value},
             write: {Z.miss(K.Checked{},xs,ys,S.bits64(id)) == Z.write(zs,S.bits64(id),False{}) : X.Reply}) ->
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +i = S.bits64(id)
  +value = X.value(xs,Z.run(K.Checked{},xs,ys,i))
  +m = Z.miss(K.Checked{},xs,ys,i)
  +saved = Z.write(zs,i,False{})
  +source = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  %Equal.sym(S.Value,value,X.value(xs,m),
    U.missing(xs,ys,value,X.value(xs,m),Q.rule(K.Checked{},xs,ys,i,None{},valid,inside,fits,miss))) : {_ == source : S.Value}
  %Equal.sym(X.Reply,m,saved,write) : {X.value(xs,_) == source : S.Value}
  Equal.trans(S.Value,X.value(xs,saved),M.run(xs,ys,id),source,
    Equal.sym(S.Value,M.run(xs,ys,id),X.value(xs,saved),publish(xs,ys,zs,id,valid,inside,fits,miss,skip)),
    U.skipped(xs,ys,zs,id,valid,inside,fits,miss,skip))

def other(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
          fail: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == False{} : Bool}) ->
  {Z.miss(K.Checked{},xs,ys,i) == Z.write(ys,i,False{}) : X.Reply}:
  +k = S.cell(S.row_at(ys,i),0n)
  +r = Z.after(K.Checked{},xs,i,X.classify(xs,ys,i,S.Exact{}))
  +next = K.allow(K.Checked{},J.allowed(xs,ys,i),r)
  +out = Z.write(ys,i,False{})
  %Equal.sym(Bool,Nat.is_eq(k,8n),False{},fail) : {Bool.pick(X.Reply,_,next,out) == out : X.Reply}
  {==}

def non_struct(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,
               +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
               +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
               +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
               +fail: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == False{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +inside = I.inside(S.bits64(id),ys,valid)
  +skip = U.bypass(xs,ys,id,inside,fail)
  (U.skipped(xs,ys,ys,id,valid,inside,fits,miss,skip),
   complete(xs,ys,ys,id,valid,inside,fits,miss,skip,other(xs,ys,S.bits64(id),fail)))
