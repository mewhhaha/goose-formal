import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./ImageTypeExpr.bend as X
import ./ImageCallFrame.bend as A
import ./ImageTypeFrame.bend as F
import ./ImageTypeStages.bend as H
import ./ImageTypePrefix.bend as J

def end(+env: G.Env,+v: G.Expr,body: {G.expand(H.section(A.program()),env) == v : G.Expr}) ->
  {G.expand(J.tail(A.program()),env) == J.tail(H.replace(A.program(),v)) : G.Expr}:
  %body : {G.expand(J.tail(A.program()),env) == J.tail(H.replace(A.program(),_)) : G.Expr}
  {==}

def finish(+node: G.Expr,+env: G.Env,+scope: G.Env,+v: G.Expr,
           same: {node == J.tail(A.program()) : G.Expr},layout: {env == scope : G.Env},
           body: {G.expand(H.section(A.program()),scope) == v : G.Expr}) ->
  {G.expand(node,env) == J.tail(H.replace(A.program(),v)) : G.Expr}:
  %Equal.sym(G.Expr,node,J.tail(A.program()),same) : {G.expand(_,env) == J.tail(H.replace(A.program(),v)) : G.Expr}
  %Equal.sym(G.Env,env,scope,layout) : {G.expand(J.tail(A.program()),_) == J.tail(H.replace(A.program(),v)) : G.Expr}
  end(scope,v,body)

def prefix(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+z: G.Expr,
           body: {G.expand(H.section(A.program()),A.base(S.Modulo{0n},xs,ys,i,env)) == z : G.Expr}) ->
  {G.expand(J.start(A.program()),F.input(xs,ys,i,env)) == J.start(H.replace(A.program(),z)) : G.Expr}:
  +m : S.Policy = S.Modulo{0n}
  +e = F.input(xs,ys,i,env)
  +a = J.start(A.program())
  +b = J.no(a)
  +c = H.rest(b)
  +d = J.no(c)
  +f = H.rest(d)
  +r = H.replace(A.program(),z)
  +h = A.read(m,ys,i)
  +k = X.kind(ys,i)
  +j : G.Env = G.Bind{N.type_hit(),h,e}
  +l : G.Env = G.Bind{N.type_kind(),k,j}
  +w = J.tail(r)
  +u : G.Expr = G.Let{N.type_answer(),H.initial(f),w}
  +t : G.Expr = G.Let{N.type_kind(),H.initial(d),u}
  +s : G.Expr = G.If{J.test(c),J.yes(c),t}
  +p : G.Expr = G.Let{N.type_hit(),H.initial(b),s}
  J.step(a,J.test(a),J.yes(a),b,e,p,{==},{==},{==},
    J.let_scope(b,N.type_hit(),H.initial(b),c,e,h,s,{==},{==},{==},{==},
    J.step(c,J.test(c),J.yes(c),d,j,t,{==},{==},{==},
    J.let_scope(d,N.type_kind(),H.initial(d),f,j,k,u,{==},{==},{==},{==},
    J.let_scope(f,N.type_answer(),H.initial(f),H.rest(f),l,S.bit(False{}),w,{==},{==},{==},{==},
    finish(H.rest(f),G.Bind{N.type_answer(),S.bit(False{}),l},A.base(m,xs,ys,i,env),z,{==},{==},body))))))

def outer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+z: G.Expr,
          body: {G.expand(H.section(A.program()),A.base(S.Modulo{0n},xs,ys,i,env)) == z : G.Expr}) ->
  {G.prepare(A.program(),F.input(xs,ys,i,env)) == H.replace(A.program(),z) : G.Expr}:
  J.begin(A.program(),J.start(A.program()),F.input(xs,ys,i,env),J.start(H.replace(A.program(),z)),{==},{==},
    prefix(xs,ys,i,env,z,body))
