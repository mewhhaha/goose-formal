import Base
import ./Capture.bend as C
import ./FlatScanClassify.bend as A
import ./FlatScanEntry.bend as E
import ./FlatScanMemoSource.bend as Q
import ./FlatScanRule.bend as Z
import ./FlatScanSize.bend as V
import ./FlatScanSkip.bend as U
import ./FlatScanWrap.bend as W
import ./FlatScanWrapped.bend as H
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageGraph.bend as I
import ./TailRule.bend as K

# A failed size reply prevents the entire scan and the final write.
def exact(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,
          inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          eight: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
          failed: {X.classify(xs,ys,i,S.Exact{}) == D.Failed{} : D.Reply}) ->
  {E.size(E.record(xs,ys),S.word(i)) == S.Fault{} : S.Value}:
  +r = X.classify(xs,ys,i,S.Exact{})
  +value = E.size(E.record(xs,ys),S.word(i))
  %Equal.sym(S.Value,value,A.one(D.value(xs,r)),A.decision(xs,ys,i,inside,eight)) :
    {_ == S.Fault{} : S.Value}
  %Equal.sym(D.Reply,r,D.Failed{},failed) : {A.one(D.value(xs,_)) == S.Fault{} : S.Value}
  {==}

def wrapped(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,
            inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
            eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
            failed: {X.classify(xs,ys,S.bits64(id),S.Modulo{m}) == D.Failed{} : D.Reply}) ->
  {W.read(xs,ys,id,m) == S.Fault{} : S.Value}:
  +i = S.bits64(id)
  +r = E.record(xs,ys)
  +test = S.binary(S.Eq{},S.Exact{},E.field(r,5n,S.word(i),0n),S.word(8n))
  +value = X.classify(xs,ys,i,S.Modulo{m})
  %Equal.sym(S.Value,test,S.bit(True{}),A.kind(xs,ys,i,inside,eight)) :
    {S.choose(_,A.one(D.value(xs,value)),U.no(xs,ys)) == S.Fault{} : S.Value}
  %Equal.sym(D.Reply,value,D.Failed{},failed) : {A.one(D.value(xs,_)) == S.Fault{} : S.Value}
  {==}

def model(+r: S.Value,+i: S.Value,failed: {E.size(r,i) == S.Fault{} : S.Value}) ->
  {E.miss(r,i) == S.Fault{} : S.Value}:
  %Equal.sym(S.Value,E.size(r,i),S.Fault{},failed) :
    {S.chain(_,+pair => S.bind(S.second(pair),+s => E.save(i,
       S.choose(S.first(pair),E.walk(r,s,i),S.apply(~S.pair,S.bit(False{}),s))))) == S.Fault{} : S.Value}
  {==}

def source(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,+size: G.Expr,+next: G.Expr,
           failed: {G.execute(size,V.base(xs,ys,id),p) == S.Fault{} : S.Value}) ->
  {G.execute(U.frame(size,next),U.entry(xs,ys,id),p) == S.Fault{} : S.Value}:
  +env = V.base(xs,ys,id)
  %Equal.sym(S.Value,G.execute(size,env,p),S.Fault{},failed) :
    {S.chain(_,+v => G.execute(next,G.Bind{28n,v,env},p)) == S.Fault{} : S.Value}
  {==}

def suspended(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,+text: G.Expr,+query: G.Expr,+next: G.Expr,
              missing: {G.eval(text,C.inputs(xs,ys,id),p) == Q.miss(xs,ys,id,p,text) : S.Value},
              prepared: {Q.rest(E.rest(G.prepare(text,C.inputs(xs,ys,id)))) == U.frame(query,next) : G.Expr},
              failed: {G.execute(query,V.base(xs,ys,id),p) == S.Fault{} : S.Value}) ->
  {G.eval(text,C.inputs(xs,ys,id),p) == S.Fault{} : S.Value}:
  +v = G.eval(text,C.inputs(xs,ys,id),p)
  +out = Q.miss(xs,ys,id,p,text)
  Equal.trans(S.Value,v,out,S.Fault{},missing,
    U.before(xs,ys,id,U.frame(query,next),S.Fault{},p,text,prepared,
      source(xs,ys,id,p,query,next,failed)))

def captured(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,
             valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
             inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool},
             fits: {D.valid_key(p,S.bits64(id)) == True{} : Bool},
             miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
             failed: {G.execute(V.site(xs,ys,id),V.base(xs,ys,id),p) == S.Fault{} : S.Value}) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),p) == S.Fault{} : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),p)
  +query = V.site(xs,ys,id)
  +next = U.rest(U.scan(U.body(xs,ys,id)),C.body10())
  suspended(xs,ys,id,p,C.tree(),query,next,
    U.missing(xs,ys,v,Q.miss(xs,ys,id,p,C.tree()),Q.captured(xs,ys,id,p,None{},valid,inside,fits,miss)),
    U.prepared(xs,ys,id),failed)

def agree(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,
          +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
          +fits: {D.valid_key(S.Exact{},S.bits64(id)) == True{} : Bool},
          +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
          eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
          failed: {X.classify(xs,ys,S.bits64(id),S.Exact{}) == D.Failed{} : D.Reply}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +i = S.bits64(id)
  +r = E.record(xs,ys)
  +inside = I.inside(i,ys,valid)
  +bad = exact(xs,ys,i,inside,eight,failed)
  +size = E.size(r,S.word64(id))
  +child = G.execute(V.site(xs,ys,id),V.base(xs,ys,id),S.Exact{})
  +call = E.miss(r,S.word64(id))
  +v = M.run(xs,ys,id)
  +src = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  Equal.trans(S.Value,v,S.Fault{},src,
    Equal.trans(S.Value,v,call,S.Fault{},
      U.missing(xs,ys,v,call,Q.model(xs,ys,id,None{},valid,inside,fits,miss)),model(r,S.word64(id),bad)),
    Equal.sym(S.Value,src,S.Fault{},captured(xs,ys,id,S.Exact{},valid,inside,fits,miss,
      Equal.trans(S.Value,child,size,S.Fault{},Equal.sym(S.Value,size,child,V.agreement(xs,ys,id)),bad))))

def rejected(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+m: Nat,
             eight: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
             failed: {X.classify(xs,ys,i,S.Modulo{m}) == D.Failed{} : D.Reply}) ->
  {Z.miss(H.mode(m),xs,ys,i) == X.Failed{} : X.Reply}:
  +k = S.cell(S.row_at(ys,i),0n)
  +r = X.classify(xs,ys,i,S.Modulo{m})
  +q = Z.after(H.mode(m),xs,i,r)
  %Equal.sym(X.Reply,Z.miss(H.mode(m),xs,ys,i),q,H.choose(Nat.is_eq(k,8n),q,Z.write(ys,i,False{}),eight)) :
    {_ == X.Failed{} : X.Reply}
  %Equal.sym(D.Reply,r,D.Failed{},failed) : {Z.after(H.mode(m),xs,i,_) == X.Failed{} : X.Reply}
  {==}

def absent(+xs: K.Rows(),+x: S.Value,failed: {x == S.Fault{} : S.Value}) ->
  {x == X.value(xs,X.Failed{}) : S.Value}:
  failed

def wrap(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,
         +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
         +miss: {Q.cache(ys,S.bits64(id)) == None{} : Maybe<&2,D.Class>},
         +eight: {Nat.is_eq(S.cell(S.row_at(ys,S.bits64(id)),0n),8n) == True{} : Bool},
         +failed: {X.classify(xs,ys,S.bits64(id),S.Modulo{m}) == D.Failed{} : D.Reply}) ->
  {X.value(xs,Z.run(H.mode(m),xs,ys,S.bits64(id))) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  +i = S.bits64(id)
  +inside = I.inside(i,ys,valid)
  +child = G.execute(V.site(xs,ys,id),V.base(xs,ys,id),S.Modulo{m})
  H.complete(xs,ys,id,m,X.Failed{},valid,inside,miss,rejected(xs,ys,i,m,eight,failed),
    absent(xs,G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}),
      captured(xs,ys,id,S.Modulo{m},valid,inside,{==},miss,Equal.trans(S.Value,child,W.read(xs,ys,id,m),S.Fault{},
        W.size(xs,ys,id,m),wrapped(xs,ys,id,m,inside,eight,failed)))))
