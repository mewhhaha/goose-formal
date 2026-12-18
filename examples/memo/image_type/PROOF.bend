import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./BINDINGS.bend as N
import ./Semantics.bend as S
import ./Model.bend as M
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./ImageTypeFrame.bend as A
import ./ImageTypeSource.bend as P
import ./ImageTypeTotal.bend as T
import ./ImageTypeEntry.bend as E
import ./LAWS.bend as L
import ./Safety.bend as Safety

def project(+v: S.Value,+src: G.Expr,+env: G.Env,+w: S.Value,+body: G.Expr,+scope: G.Env,
            model: {v == w : S.Value},tree: {src == body : G.Expr},args: {env == scope : G.Env},
            ok: {w == G.eval(body,scope,S.Exact{}) : S.Value}) ->
  {v == G.eval(src,env,S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,v,w,model) : {_ == G.eval(src,env,S.Exact{}) : S.Value}
  %Equal.sym(G.Expr,src,body,tree) : {w == G.eval(_,env,S.Exact{}) : S.Value}
  %Equal.sym(G.Env,env,scope,args) : {w == G.eval(body,_,S.Exact{}) : S.Value}
  ok

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  project(M.run(xs,ys,id),C.tree(),C.inputs(xs,ys,id),N.model(xs,ys,id),N.classify(),
    A.input(xs,ys,S.bits64(id),G.EmptyEnv{}),{==},{==},{==},P.translation(xs,ys,id,G.EmptyEnv{}))

def L.image(xs,ys,id):
  P.model(xs,ys,id)

def L.outside(xs,ys,id,out):
  +xs = xs
  +ys = ys
  +id = id
  %Equal.sym(S.Value,M.run(xs,ys,id),X.result(S.Exact{},xs,ys,S.bits64(id)),L.image(xs,ys,id)) :
    {_ == X.value(xs,X.Flagged{False{},ys}) : S.Value}
  %T.skip(S.Exact{},xs,ys,S.bits64(id),out) :
    {X.result(S.Exact{},xs,ys,S.bits64(id)) == X.value(xs,_) : S.Value}
  {==}

def L.cached(xs,ys,id,c,inside,valid,hit):
  +xs = xs
  +ys = ys
  +id = id
  +c = c
  +i = S.bits64(id)
  +end = X.value(xs,X.Flagged{Nat.is_eq(D.size(c),1n),ys})
  +miss = X.miss(xs,ys,i,S.Exact{},S.row_at(ys,i))
  +r = X.select(ys,X.lookup(ys,i),miss)
  +key = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
  %Equal.sym(S.Value,M.run(xs,ys,id),X.result(S.Exact{},xs,ys,i),L.image(xs,ys,id)) : {_ == end : S.Value}
  %Equal.sym(Bool,X.outside(i,ys),False{},inside) :
    {X.value(xs,Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,key,r,X.Failed{}))) == end : S.Value}
  %Equal.sym(Bool,key,True{},valid) :
    {X.value(xs,Bool.pick(X.Reply,_,r,X.Failed{})) == end : S.Value}
  %Equal.sym(Maybe<&2,D.Class>,X.lookup(ys,i),Some{c},hit) : {X.value(xs,X.select(ys,_,miss)) == end : S.Value}
  {==}

def L.succeeds(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.observe(xs,M.run(xs,ys,id),X.run(S.Exact{},xs,ys,S.bits64(id)),
    T.total(xs,ys,S.bits64(id),E.checked(xs,ys,id,ok)),L.image(xs,ys,id))

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.answer(xs,M.run(xs,ys,id),L.succeeds(xs,ys,id,ok))

def Safety.satisfiable():
  ([],[[3n]],0n,{==})
