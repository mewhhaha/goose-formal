import Base
import ./Capture.bend as C
import ./FlatScanArmAdmission.bend as A
import ./FlatScanArmRegion.bend as B
import ./FlatScanEntry.bend as E
import ./FlatScanMemoSource.bend as Q
import ./FlatScanPlain.bend as P
import ./FlatScanRegion.bend as R
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeGraph.bend as J
import ./StorageGraph.bend as I
import ./TailRule.bend as K

def admitted(+a: Z.Action,valid: {A.complete(a) == True{} : Bool}) ->
  {A.admitted(K.Checked{},a) == True{} : Bool}:
  valid

# The independent rule must reach an exit. A break is an exit even
# when the first successful reference was hundreds of fields earlier.
def checked(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,
            +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
            +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
            +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
            +eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
            allowed: {J.allowed(xs,ys,S.bits64(id)) == True{} : Bool},
            +result: {X.classify(xs,ys,S.bits64(id),S.Exact{}) == D.Sized{D.Class1{},zs} : D.Reply},
            +actual: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
            +ok: {A.complete(Z.walk(1n+S.rows(xs),K.Checked{},xs,zs,R.first(xs,zs,S.bits64(id)),False{})) == True{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value} &
  {X.value(xs,Z.run(K.Checked{},xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +inside = I.inside(S.bits64(id),ys,valid)
  +i = S.bits64(id)
  +size = P.current(xs,ys,zs,i,S.Exact{},D.Class1{},result)
  +still : {Nat.is_lt(i,S.rows(zs)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(zs),S.rows(ys),size) : {Nat.is_lt(i,_) == True{} : Bool}
    inside
  +one = P.resize(E.record(xs,ys),S.word(i),S.word64(id),P.yes(xs,zs),{==},
    P.positive(xs,ys,zs,i,inside,eight,result))
  +walk = Z.walk(1n+S.rows(xs),K.Checked{},xs,zs,R.first(xs,zs,i),False{})
  +a = B.bridge(xs,ys,zs,id,K.Checked{},S.Exact{},{==},size,still,actual,admitted(walk,ok))
  +b = B.model(xs,ys,zs,id,size,still,actual,ok)
  +value = X.value(xs,Z.run(K.Checked{},xs,ys,i))
  P.observed(xs,ys,zs,id,walk,valid,inside,fits,miss,one,a,b,
    P.stored(xs,value,S.word(i),S.word64(id),P.run(xs,zs,i),walk,{==},{==},
      P.rule(xs,ys,zs,i,valid,inside,fits,miss,P.guarded(xs,ys,zs,i,eight,allowed,result),
        P.scan(xs,zs,i,still,actual))))
