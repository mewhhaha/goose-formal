import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FlatScanEntry.bend as E
import ./FlatScanMemoSource.bend as Q
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./Model.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageGraph.bend as I
import ./TailRule.bend as K

# A nonnegative in-range key can still fail the exact 32-bit cast.
# The failing getter precedes both the cache test and its continuation.
def getter(+ys: K.Rows(),+i: Nat,
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           failed: {D.valid_key(S.Exact{},i) == False{} : Bool}) ->
  {Q.get(ys,i,Nat.is_lt(i,S.rows(ys)),S.cast32(S.Exact{},S.word(i))) == S.Fault{} : S.Value}:
  +tag = S.word(B.low(32n,i))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {Q.get(ys,i,_,S.cast32(S.Exact{},S.word(i))) == S.Fault{} : S.Value}
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(i)),S.within(D.valid_key(S.Exact{},i),tag),Q.cast(S.Exact{},i)) :
    {Q.get(ys,i,True{},_) == S.Fault{} : S.Value}
  %Equal.sym(Bool,D.valid_key(S.Exact{},i),False{},failed) :
    {Q.get(ys,i,True{},S.within(_,tag)) == S.Fault{} : S.Value}
  {==}

def stop(+r: S.Value,+h: S.Value,miss: @+v: S.Value -> S.Value,failed: {h == S.Fault{} : S.Value}) ->
  {Q.decide(r,h,miss) == S.Fault{} : S.Value}:
  %Equal.sym(S.Value,h,S.Fault{},failed) : {Q.decide(r,_,miss) == S.Fault{} : S.Value}
  {==}

def run(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+tail: G.Expr,
        failed: {Q.get(ys,S.bits64(id),Nat.is_lt(S.bits64(id),S.rows(ys)),
                          S.cast32(S.Exact{},S.word64(id))) == S.Fault{} : S.Value}) ->
  {G.execute(Q.frame(tail),C.inputs(xs,ys,id),S.Exact{}) == S.Fault{} : S.Value}:
  +env = C.inputs(xs,ys,id)
  +i = S.bits64(id)
  +b = Nat.is_lt(i,S.rows(ys))
  stop(E.record(xs,ys),Q.get(ys,i,b,S.cast32(S.Exact{},S.word(i))),
    +h => G.execute(tail,G.Bind{5n,h,env},S.Exact{}),failed)

def source(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+text: G.Expr,
           valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
           entry: {G.eval(text,C.inputs(xs,ys,id),S.Exact{}) ==
                    Bool.pick(S.Value,X.outside(S.bits64(id),ys),E.rejected(xs,ys),E.source(xs,ys,id,S.Exact{},text)) : S.Value},
           memo: {E.rest(G.prepare(text,C.inputs(xs,ys,id))) ==
                  Q.frame(Q.rest(E.rest(G.prepare(text,C.inputs(xs,ys,id))))) : G.Expr},
           failed: {Q.get(ys,S.bits64(id),Nat.is_lt(S.bits64(id),S.rows(ys)),
                          S.cast32(S.Exact{},S.word64(id))) == S.Fault{} : S.Value}) ->
  {G.eval(text,C.inputs(xs,ys,id),S.Exact{}) == S.Fault{} : S.Value}:
  +env = C.inputs(xs,ys,id)
  +body = E.rest(G.prepare(text,env))
  +test = G.execute(body,env,S.Exact{})
  %Equal.sym(S.Value,G.eval(text,env,S.Exact{}),test,
    Q.available(X.outside(S.bits64(id),ys),G.eval(text,env,S.Exact{}),E.rejected(xs,ys),test,test,valid,entry,{==})) :
    {_ == S.Fault{} : S.Value}
  %Equal.sym(G.Expr,body,Q.frame(Q.rest(body)),memo) :
    {G.execute(_,env,S.Exact{}) == S.Fault{} : S.Value}
  run(xs,ys,id,Q.rest(body),failed)

def agree(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,
          +valid: {X.outside(S.bits64(id),ys) == False{} : Bool},
          failed: {D.valid_key(S.Exact{},S.bits64(id)) == False{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +r = E.record(xs,ys)
  +i = S.bits64(id)
  +key = S.word(i)
  +bad = getter(ys,i,I.inside(i,ys,valid),failed)
  +model = M.run(xs,ys,id)
  +src = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  Equal.trans(S.Value,model,S.Fault{},src,
    Q.available(X.outside(i,ys),model,E.rejected(xs,ys),E.read(r,key),S.Fault{},
      valid,E.model_entry(xs,ys,id),stop(r,M.callee0(r,key,S.word(6n)),+h => E.miss(r,key),bad)),
    Equal.sym(S.Value,src,S.Fault{},source(xs,ys,id,C.tree(),valid,E.source_entry(xs,ys,id,S.Exact{}),
      Q.prepare(xs,ys,id),bad)))
