import Base
import ./ImageTypeStages.bend as H
import ./ImageTypePrefix.bend as J
import ./ImageTypeFrame.bend as A
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./ImageTypeExpr.bend as X
import ./QueryAgreement.bend as Q

# Factor proofs at syntax boundaries. Normalizing the second query
# before rewriting its bound would expand the first whole recursion.
def ready(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+a: G.Expr,+v: S.Value,
          code: {G.expand(H.initial(H.section(N.classify())),A.base(S.Modulo{0n},xs,ys,i,env)) ==
            A.plug(H.initial(H.section(N.classify())),a,G.Abort{}) : G.Expr},
          value: {G.sizing(A.plug(H.initial(H.section(N.classify())),a,G.Abort{}),A.base(S.Modulo{0n},xs,ys,i,env)) == v : S.Value}) ->
  {G.prepare(N.classify(),A.input(xs,ys,i,env)) == A.caller(a,H.width(v)) : G.Expr}:
  +f = A.plug(H.initial(H.section(N.classify())),a,G.Abort{})
  +z = H.plug(f,v)
  Equal.trans(G.Expr,G.prepare(N.classify(),A.input(xs,ys,i,env)),H.replace(N.classify(),z),A.caller(a,H.width(v)),
    J.outer(xs,ys,i,env,z,H.inject(A.base(S.Modulo{0n},xs,ys,i,env),f,v,code,value)),H.joined(a,v))

def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.prepare(N.classify(),A.input(xs,ys,i,env)) ==
    A.caller(Q.tree(1n+S.rows(ys),1n+S.rows(xs)),H.width(H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))))) : G.Expr}:
  ready(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs)),H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))),
    H.first(xs,ys,i,env),H.sized(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))))

def evaluate(+src: G.Expr,+env: G.Env,+p: S.Policy,+tree: G.Expr,+v: S.Value,
             ok: {G.prepare(src,env) == tree : G.Expr},out: {G.execute(tree,env,p) == v : S.Value}) ->
  {G.eval(src,env,p) == v : S.Value}:
  %Equal.sym(G.Expr,G.prepare(src,env),tree,ok) : {G.execute(_,env,p) == v : S.Value}
  out

def enter(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+a: G.Expr,+v: S.Value,
          ok: {G.prepare(N.classify(),A.input(xs,ys,i,env)) == A.caller(a,H.width(v)) : G.Expr}) ->
  {G.eval(N.classify(),A.input(xs,ys,i,env),p) ==
    X.run(p,xs,ys,i,A.child(p,xs,ys,i,env,a),A.search(p,i,A.base(p,xs,ys,i,env),H.width(v))) : S.Value}:
  evaluate(N.classify(),A.input(xs,ys,i,env),p,A.caller(a,H.width(v)),
    X.run(p,xs,ys,i,A.child(p,xs,ys,i,env,a),A.search(p,i,A.base(p,xs,ys,i,env),H.width(v))),
    ok,A.execute(p,xs,ys,i,env,a,H.width(v)))

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.eval(N.classify(),A.input(xs,ys,i,env),p) ==
    X.run(p,xs,ys,i,A.child(p,xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))),
      A.search(p,i,A.base(p,xs,ys,i,env),H.width(H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs)))))) : S.Value}:
  enter(p,xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs)),H.budget(xs,ys,i,env,Q.tree(1n+S.rows(ys),1n+S.rows(xs))),
    prepared(xs,ys,i,env))
