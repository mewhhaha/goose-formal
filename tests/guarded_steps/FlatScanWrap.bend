import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FlatScanClassify.bend as A
import ./FlatScanEntry.bend as E
import ./FlatScanMemoSource.bend as M
import ./FlatScanRule.bend as Z
import ./FlatScanSize.bend as V
import ./FlatScanSkip.bend as U
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as L
import ./QueryAgreement.bend as Q
import ./Semantics.bend as S
import ./SharedSize.bend as H
import ./SizeClass.bend as D
import ./SizeMemo.bend as J
import ./SizePlan.bend as P
import ./TailRule.bend as K

# Follow the same captured call under wrapping arithmetic. The saved
# record is the one returned by the size query, including all its writes.
def read(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,m: Nat) -> S.Value:
  +i = S.bits64(id)
  +value = D.value(xs,X.classify(xs,ys,i,S.Modulo{m}))
  V.choose(E.record(xs,ys),S.word(i),value)

def enter(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,+child: G.Expr,
          call: {G.execute(child,P.environment(xs,ys,S.bits64(id),V.base(xs,ys,id)),S.Modulo{m}) ==
                 D.value(xs,X.classify(xs,ys,S.bits64(id),S.Modulo{m})) : S.Value}) ->
  {G.execute(V.conditional(child),V.base(xs,ys,id),S.Modulo{m}) == read(xs,ys,id,m) : S.Value}:
  +i = S.bits64(id)
  +env = V.base(xs,ys,id)
  %call : {G.execute(V.conditional(child),env,S.Modulo{m}) == V.choose(E.record(xs,ys),S.word(i),_) : S.Value}
  {==}

def size(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat) ->
  {G.execute(V.site(xs,ys,id),V.base(xs,ys,id),S.Modulo{m}) == read(xs,ys,id,m) : S.Value}:
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  +child = Q.tree(depth,links)
  %Equal.sym(G.Expr,V.site(xs,ys,id),V.conditional(child),V.prepared(xs,ys,id)) :
    {G.execute(_,V.base(xs,ys,id),S.Modulo{m}) == read(xs,ys,id,m) : S.Value}
  enter(xs,ys,id,m,child,H.size(depth,links,S.Modulo{m},xs,ys,S.bits64(id),V.base(xs,ys,id)))

def other(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,
          inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
          fail: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == False{} : Bool}) ->
  {read(xs,ys,id,m) == U.no(xs,ys) : S.Value}:
  +i = S.bits64(id)
  +r = E.record(xs,ys)
  +test = S.binary(S.Eq{},S.Exact{},E.field(r,5n,S.word(i),0n),S.word(8n))
  +value = D.value(xs,X.classify(xs,ys,i,S.Modulo{m}))
  %Equal.sym(S.Value,test,S.bit(False{}),U.kind(xs,ys,i,inside,fail)) :
    {S.choose(_,A.one(value),U.no(xs,ys)) == U.no(xs,ys) : S.Value}
  {==}

def negative(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,+c: D.Class,
             inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
             result: {X.classify(xs,ys,S.bits64(id),S.Modulo{m}) == D.Sized{c,zs} : D.Reply},
             skip: {Nat.is_eq(D.size(c),1n) == False{} : Bool}) ->
  {read(xs,ys,id,m) == U.no(xs,zs) : S.Value}:
  +i = S.bits64(id)
  +r = E.record(xs,ys)
  +test = S.binary(S.Eq{},S.Exact{},E.field(r,5n,S.word(i),0n),S.word(8n))
  +value = X.classify(xs,ys,i,S.Modulo{m})
  %Equal.sym(S.Value,test,S.bit(True{}),A.kind(xs,ys,i,inside,eight)) :
    {S.choose(_,A.one(D.value(xs,value)),U.no(xs,ys)) == U.no(xs,zs) : S.Value}
  %Equal.sym(D.Reply,value,D.Sized{c,zs},result) : {A.one(D.value(xs,_)) == U.no(xs,zs) : S.Value}
  %Equal.sym(Bool,Nat.is_eq(D.size(c),1n),False{},skip) :
    {S.apply(~S.pair,S.bit(_),E.record(xs,zs)) == U.no(xs,zs) : S.Value}
  {==}

def setter(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+env: G.Env,+m: Nat) ->
  {G.execute(C.body10(),U.args(xs,ys,i,env),S.Modulo{m}) ==
   I.after(J.prepare(xs,ys,i,S.word(B.low(32n,i)),Nat.is_lt(i,S.rows(ys))),i,6n,1n) : S.Value}:
  {==}

def update(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+env: G.Env,+m: Nat,
           +inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {U.done(G.execute(C.body10(),U.args(xs,ys,i,env),S.Modulo{m})) == X.value(xs,Z.write(ys,i,False{})) : S.Value}:
  +b = Nat.is_lt(i,S.rows(ys))
  +tag = B.low(32n,i)
  +call = G.execute(C.body10(),U.args(xs,ys,i,env),S.Modulo{m})
  +revised = I.replace(L.clean(ys,i,tag),i,6n,1n)
  %Equal.sym(S.Value,call,I.after(J.prepare(xs,ys,i,S.word(tag),b),i,6n,1n),setter(xs,ys,i,env,m)) :
    {U.done(_) == X.value(xs,Z.write(ys,i,False{})) : S.Value}
  %Equal.sym(Bool,b,True{},inside) :
    {U.done(I.after(J.prepare(xs,ys,i,S.word(tag),_),i,6n,1n)) ==
     X.value(xs,Bool.pick(X.Reply,_,X.Flagged{False{},revised},X.Failed{})) : S.Value}
  %Equal.sym(S.Value,I.after(J.prepare(xs,ys,i,S.word(tag),True{}),i,6n,1n),E.record(xs,revised),
    J.written(xs,ys,i,tag,6n,1n,inside)) :
    {U.done(_) == X.value(xs,X.Flagged{False{},revised}) : S.Value}
  {==}

def test(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,+x: G.Expr,
         +inside: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool}) ->
  {G.execute(U.rest(x,C.body10()),G.Bind{28n,U.no(xs,zs),V.base(xs,ys,id)},S.Modulo{m}) ==
   X.value(xs,Z.write(zs,S.bits64(id),False{})) : S.Value}:
  +i = S.bits64(id)
  +env = U.current(xs,ys,zs,id)
  +entry : G.Env = G.Bind{28n,U.no(xs,zs),V.base(xs,ys,id)}
  +value = G.execute(C.body10(),U.args(xs,zs,i,env),S.Modulo{m})
  %Equal.sym(S.Value,G.execute(U.rest(x,C.body10()),entry,S.Modulo{m}),U.done(value),
    U.after(xs,ys,zs,id,x,C.body10(),S.Modulo{m})) :
    {_ == X.value(xs,Z.write(zs,i,False{})) : S.Value}
  update(xs,zs,i,env,m,inside)

def skipped(+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+id: Nat,+m: Nat,
            +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
            +inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
            +present: {Nat.is_lt(S.bits64(id),S.rows(zs)) == True{} : Bool},
            +miss: {M.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
            +skip: {read(xs,ys,id,m) == U.no(xs,zs) : S.Value}) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) == X.value(xs,Z.write(zs,S.bits64(id),False{})) : S.Value}:
  +p : S.Policy = S.Modulo{m}
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),p)
  +out = X.value(xs,Z.write(zs,S.bits64(id),False{}))
  +query = V.site(xs,ys,id)
  +x = U.scan(U.body(xs,ys,id))
  +next = U.rest(x,C.body10())
  +ok = Equal.trans(S.Value,G.execute(query,V.base(xs,ys,id),p),read(xs,ys,id,m),U.no(xs,zs),
    size(xs,ys,id,m),skip)
  %Equal.sym(S.Value,v,M.miss(xs,ys,id,p,C.tree()),
    U.missing(xs,ys,v,M.miss(xs,ys,id,p,C.tree()),M.captured(xs,ys,id,p,None{},valid,inside,{==},miss))) : {_ == out : S.Value}
  U.before(xs,ys,id,U.frame(query,next),out,p,C.tree(),U.prepared(xs,ys,id),
    U.use_size(xs,ys,zs,id,query,next,out,p,ok,test(xs,ys,zs,id,m,x,present)))

def non_struct(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,
               +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
               +inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
               +miss: {M.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
               fail: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == False{} : Bool}) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) == X.value(xs,Z.write(ys,S.bits64(id),False{})) : S.Value}:
  skipped(xs,ys,ys,id,m,valid,inside,inside,miss,other(xs,ys,id,m,inside,fail))
