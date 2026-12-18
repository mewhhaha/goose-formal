import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./ImageCallFrame.bend as A
import ./ImageTypeFrame.bend as F
import ./ImageCallStages.bend as H
import ./ImageTypeStages.bend as U
import ./ImageCallPrefix.bend as J
import ./ImageTypeCapture.bend as T
import ./SizeCheckQuery.bend as Q
import ./ImageCheck.bend as I

def ready(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+a: G.Expr,+v: S.Value,
          code: {G.expand(U.initial(U.section(A.program())),A.base(S.Modulo{0n},xs,ys,i,env)) ==
            F.plug(U.initial(U.section(A.program())),a,G.Abort{}) : G.Expr},
          value: {G.sizing(F.plug(U.initial(U.section(A.program())),a,G.Abort{}),A.base(S.Modulo{0n},xs,ys,i,env)) == v : S.Value}) ->
  {G.prepare(A.program(),F.input(xs,ys,i,env)) == A.caller(a,H.width(v)) : G.Expr}:
  +f = F.plug(U.initial(U.section(A.program())),a,G.Abort{})
  +z = H.plug(f,v)
  Equal.trans(G.Expr,G.prepare(A.program(),F.input(xs,ys,i,env)),U.replace(A.program(),z),A.caller(a,H.width(v)),
    J.outer(xs,ys,i,env,z,H.inject(A.base(S.Modulo{0n},xs,ys,i,env),f,v,code,value)),H.joined(a,v))

def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.prepare(A.program(),F.input(xs,ys,i,env)) ==
    A.caller(Q.tree(1n+S.rows(ys),1n+S.rows(xs)),H.width(H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))))) : G.Expr}:
  ready(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs)),H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))),
    H.first(xs,ys,i,env),H.sized(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))))

def enter(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+a: G.Expr,+v: S.Value,
          ok: {G.prepare(A.program(),F.input(xs,ys,i,env)) == A.caller(a,H.width(v)) : G.Expr}) ->
  {G.eval(A.program(),F.input(xs,ys,i,env),S.Exact{}) ==
    A.run(xs,ys,i,A.size(S.Exact{},xs,ys,i,env,a),F.search(S.Exact{},i,A.base(S.Exact{},xs,ys,i,env),I.marked(H.width(v)))) : S.Value}:
  T.evaluate(A.program(),F.input(xs,ys,i,env),S.Exact{},A.caller(a,H.width(v)),
    A.run(xs,ys,i,A.size(S.Exact{},xs,ys,i,env,a),F.search(S.Exact{},i,A.base(S.Exact{},xs,ys,i,env),I.marked(H.width(v)))),
    ok,A.execute(xs,ys,i,env,a,H.width(v)))

def source(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.eval(A.program(),F.input(xs,ys,i,env),S.Exact{}) ==
    A.run(xs,ys,i,A.size(S.Exact{},xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))),
      F.search(S.Exact{},i,A.base(S.Exact{},xs,ys,i,env),I.marked(H.width(H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))))))) : S.Value}:
  enter(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs)),H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))),
    prepared(xs,ys,i,env))
