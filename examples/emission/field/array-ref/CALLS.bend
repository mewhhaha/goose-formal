import Base
import ./ArrayRefCalls.bend as M
import ./ArrayRefSource.bend as R
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./DecimalParts.bend as P
import ./Goose.bend as G
import ./PROOF.bend as User
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S

def checked() -> {K.enforce(C.tree(),Requires.rules()) == M.program() : G.Expr}:
  {==}

def project(+e: G.Expr,+f: G.Expr,+env: G.Env,+a: G.Expr,+b: G.Expr,+scope: G.Env,one: {e == a : G.Expr},two: {f == b : G.Expr},args: {env == scope : G.Env},
            ok: {G.eval(a,scope,S.Exact{}) == G.eval(b,scope,S.Exact{}) : S.Value}) ->
  {G.eval(e,env,S.Exact{}) == G.eval(f,env,S.Exact{}) : S.Value}:
  %Equal.sym(G.Expr,e,a,one) : {G.eval(_,env,S.Exact{}) == G.eval(f,env,S.Exact{}) : S.Value}
  %Equal.sym(G.Expr,f,b,two) : {G.eval(a,env,S.Exact{}) == G.eval(_,env,S.Exact{}) : S.Value}
  %Equal.sym(G.Env,env,scope,args) : {G.eval(a,_,S.Exact{}) == G.eval(b,_,S.Exact{}) : S.Value}
  ok

def Safety.calls(nodes,types,out,serial,channels,value,id,ok):
  +xs = nodes
  +ys = types
  +os = out
  +serial = serial
  +t = channels
  +word = value
  +id = id
  project(K.enforce(C.tree(),Requires.rules()),C.tree(),C.inputs(xs,ys,os,serial,t,word,id),M.program(),R.program(),R.input(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,word)),
    checked(),User.tree(),User.inputs(xs,ys,os,serial,t,word,id),
    M.calls(xs,ys,B.low(64n,id),os,B.low(64n,serial),t,B.low(64n,word),P.masked(64n,serial),P.masked(64n,word),User.admitted(xs,ys,os,serial,t,word,id,ok)))
