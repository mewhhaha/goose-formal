import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./BINDINGS.bend as N
import ./Contracts.bend as K
import ./Requires.bend as Q
import ./ImageTypeFrame.bend as F
import ./ImageTypeEntry.bend as E
import ./ImageCalls.bend as P
import ./Safety.bend as Safety

def project(+tree: G.Expr,+env: G.Env,+body: G.Expr,+scope: G.Env,
            same: {tree == body : G.Expr},args: {env == scope : G.Env},
            ok: {G.eval(K.enforce(body,Q.rules()),scope,S.Exact{}) == G.eval(body,scope,S.Exact{}) : S.Value}) ->
  {G.eval(K.enforce(tree,Q.rules()),env,S.Exact{}) == G.eval(tree,env,S.Exact{}) : S.Value}:
  %Equal.sym(G.Expr,tree,body,same) :
    {G.eval(K.enforce(_,Q.rules()),env,S.Exact{}) == G.eval(_,env,S.Exact{}) : S.Value}
  %Equal.sym(G.Env,env,scope,args) :
    {G.eval(K.enforce(body,Q.rules()),_,S.Exact{}) == G.eval(body,_,S.Exact{}) : S.Value}
  ok

def Safety.calls(xs,ys,id,allowed):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  project(C.tree(),C.inputs(xs,ys,id),N.classify(),F.input(xs,ys,i,G.EmptyEnv{}),{==},{==},
    P.calls(xs,ys,i,G.EmptyEnv{},E.checked(xs,ys,id,allowed)))
