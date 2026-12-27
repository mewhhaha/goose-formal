import Base
import ./Capture.bend as C
import ./FlatScanClassify.bend as A
import ./FlatScanEntry.bend as E
import ./FlatScanFold.bend as F
import ./FlatScanMemoSource.bend as Q
import ./FlatScanPlain.bend as P
import ./FlatScanRegion.bend as R
import ./FlatScanRule.bend as Z
import ./FlatScanSize.bend as V
import ./FlatScanSkip.bend as U
import ./FlatScanStable.bend as B
import ./FlatScanWalk.bend as H
import ./FlatScanWrap.bend as W
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./TailRule.bend as K

def positive(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,
             inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
             result: {X.classify(xs,ys,S.bits64(id),S.Modulo{m}) == D.Sized{D.Class1{},zs} : D.Reply}) ->
  {W.read(xs,ys,id,m) == P.yes(xs,zs) : S.Value}:
  +i = S.bits64(id)
  +r = E.record(xs,ys)
  +test = S.binary(S.Eq{},S.Exact{},E.field(r,5n,S.word(i),0n),S.word(8n))
  +value = X.classify(xs,ys,i,S.Modulo{m})
  %Equal.sym(S.Value,test,S.bit(True{}),A.kind(xs,ys,i,inside,eight)) :
    {S.choose(_,A.one(D.value(xs,value)),U.no(xs,ys)) == P.yes(xs,zs) : S.Value}
  %Equal.sym(D.Reply,value,D.Sized{D.Class1{},zs},result) : {A.one(D.value(xs,_)) == P.yes(xs,zs) : S.Value}
  {==}

def publish(e: G.Env,v: S.Value,+m: Nat) -> S.Value:
  P.publish(e,v,C.body10(),S.Modulo{m})

def update(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,+e: G.Env,+code: G.Expr,+out: S.Value,
           key: {G.lookup(e,1n) == S.word(i) : S.Value},
           assigned: {U.done(G.execute(code,U.args(xs,ys,i,P.context(xs,ys,False{},e)),S.Modulo{m})) == out : S.Value}) ->
  {P.publish(e,U.no(xs,ys),code,S.Modulo{m}) == out : S.Value}:
  +p : S.Policy = S.Modulo{m}
  +read = P.reading(xs,ys,False{},e,code,p,G.lookup(e,1n))
  %Equal.sym(S.Value,P.publish(e,U.no(xs,ys),code,p),U.done(read),P.selected(xs,ys,False{},e,code,p)) :
    {_ == out : S.Value}
  %Equal.sym(S.Value,G.lookup(e,1n),S.word(i),key) : {U.done(P.reading(xs,ys,False{},e,code,p,_)) == out : S.Value}
  assigned

def write(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,+e: G.Env,
          present: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          key: {G.lookup(e,1n) == S.word(i) : S.Value}) ->
  {publish(e,U.no(xs,ys),m) == X.value(xs,Z.write(ys,i,False{})) : S.Value}:
  update(xs,ys,i,m,e,C.body10(),X.value(xs,Z.write(ys,i,False{})),key,
    W.update(xs,ys,i,P.context(xs,ys,False{},e),m,present))

def save(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,
         present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool}) ->
  {publish(R.base(xs,ys,zs,id),U.no(xs,zs),m) == X.value(xs,Z.write(zs,S.bits64(id),False{})) : S.Value}:
  write(xs,zs,S.bits64(id),m,R.base(xs,ys,zs,id),present,{==})

def stored(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,+j: Nat,+ok: Bool,
           present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool}) ->
  {publish(R.base(xs,ys,zs,id),F.answer(False{},xs,zs,j,False{},ok),m) ==
   X.value(xs,Z.write(zs,S.bits64(id),Bool.and(ok,False{}))) : S.Value}:
  match ok:
    case True{}: save(xs,ys,zs,id,m,present)
    case False{}: save(xs,ys,zs,id,m,present)

def settled(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+ts: K.Rows(),+id: Nat,+m: Nat,+j: Nat,+b: Bool,+ok: Bool,
            present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
            held: {b == False{} : Bool} & {ts == zs : K.Rows()}) ->
  {publish(R.base(xs,ys,zs,id),F.answer(False{},xs,ts,j,b,ok),m) ==
   X.value(xs,Z.write(ts,S.bits64(id),Bool.and(ok,b))) : S.Value}:
  (still,same) = held
  +i = S.bits64(id)
  +e = R.base(xs,ys,zs,id)
  %Equal.sym(Bool,b,False{},still) :
    {publish(e,F.answer(False{},xs,ts,j,_,ok),m) == X.value(xs,Z.write(ts,i,Bool.and(ok,_))) : S.Value}
  %Equal.sym(K.Rows(),ts,zs,same) :
    {publish(e,F.answer(False{},xs,_,j,False{},ok),m) == X.value(xs,Z.write(_,i,Bool.and(ok,False{}))) : S.Value}
  stored(xs,ys,zs,id,m,j,ok,present)

def finish(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,+a: Z.Action,
           present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool}) ->
  @held: B.Stable(zs,False{},a) ->
  {publish(R.base(xs,ys,zs,id),F.value(False{},xs,a),m) == X.value(xs,Z.finish(S.bits64(id),a)) : S.Value}:
  match a:
    case Z.Fault{}: held => {==}
    case Z.More{j,b,ts}: held => {==}
    case Z.Finished{+j,+b,+ok,+ts}:
      held => settled(xs,ys,zs,ts,id,m,j,b,ok,present,held)

def scan(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,+mode: K.Mode,+x: G.Expr,
         go: {G.execute(x,R.base(xs,ys,zs,id),S.Modulo{m}) ==
               F.value(False{},xs,Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{})) : S.Value},
         present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
         held: B.Stable(zs,False{},Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{}))) ->
  {G.execute(U.rest(x,C.body10()),G.Bind{28n,P.yes(xs,zs),V.base(xs,ys,id)},S.Modulo{m}) ==
    X.value(xs,Z.finish(S.bits64(id),Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{}))) : S.Value}:
  +i = S.bits64(id)
  +a = Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,i),False{})
  P.route(xs,ys,zs,id,x,C.body10(),S.Modulo{m},F.value(False{},xs,a),X.value(xs,Z.finish(i,a)),
    go,finish(xs,ys,zs,id,m,a,present)(held))

def captured(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,+mode: K.Mode,
             +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             +inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             +present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
             miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
             eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
             result: {X.classify(xs,ys,S.bits64(id),S.Modulo{m}) == D.Sized{D.Class1{},zs} : D.Reply},
             actual: {Nat.is_lt(R.declaration(zs,S.bits64(id)),S.rows(xs)) == True{} : Bool},
             +ok: {H.simple(1n+S.rows(xs),xs,zs,R.first(xs,zs,S.bits64(id))) == True{} : Bool}) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) ==
   X.value(xs,Z.finish(S.bits64(id),Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,S.bits64(id)),False{}))) : S.Value}:
  +p : S.Policy = S.Modulo{m}
  +i = S.bits64(id)
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),p)
  +out = X.value(xs,Z.finish(i,Z.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,i),False{})))
  +query = V.site(xs,ys,id)
  +x = R.selected(xs,ys,id)
  +next = U.rest(x,C.body10())
  +size = Equal.trans(S.Value,G.execute(query,V.base(xs,ys,id),p),W.read(xs,ys,id,m),P.yes(xs,zs),
    W.size(xs,ys,id,m),positive(xs,ys,zs,id,m,inside,eight,result))
  +simple = H.simple(1n+S.rows(xs),xs,zs,R.first(xs,zs,i))
  +go = R.run(xs,ys,zs,id,p,mode,present,actual,P.admits(simple,ok))
  %Equal.sym(S.Value,v,Q.miss(xs,ys,id,p,C.tree()),
    U.missing(xs,ys,v,Q.miss(xs,ys,id,p,C.tree()),Q.captured(xs,ys,id,p,None{},valid,inside,{==},miss))) : {_ == out : S.Value}
  U.before(xs,ys,id,U.frame(query,next),out,p,C.tree(),U.prepared(xs,ys,id),
    P.frame(xs,ys,zs,id,p,query,next,out,size,scan(xs,ys,zs,id,m,mode,x,go,present,
      B.walk(1n+S.rows(xs),mode,xs,zs,R.first(xs,zs,i),False{})(P.admits(simple,ok)))))
