import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./ImageTypeExpr.bend as X
import ./SizePlan.bend as P
import ./ImageTypeFrame.bend as F
import ./ImageTypeStages.bend as H
import ./ImageCallFrame.bend as A
import ./SizeCheckQuery.bend as Q
import ./ImageCheck.bend as I

def first(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.expand(H.initial(H.section(A.program())),A.base(S.Modulo{0n},xs,ys,i,env)) ==
    F.plug(H.initial(H.section(A.program())),Q.tree(1n+S.rows(ys),1n+S.rows(xs)),G.Abort{}) : G.Expr}:
  {==}

def width(+v: S.Value) -> G.Expr:
  I.code(S.visits(S.member(S.second(v),5n)),S.visits(S.member(S.second(v),4n)))

def last(+v: S.Value,+env: G.Env) ->
  {G.expand(H.rest(H.section(A.program())),G.Bind{N.type_pair(),v,env}) ==
    F.plug(H.rest(H.section(A.program())),G.Abort{},width(v)) : G.Expr}:
  {==}

def split(+env: G.Env) ->
  {G.expand(H.section(A.program()),env) ==
    G.Let{N.type_pair(),G.expand(H.initial(H.section(A.program())),env),G.expand(H.rest(H.section(A.program())),G.extend_scope(N.type_pair(),G.expand(H.initial(H.section(A.program())),env),env))} : G.Expr}:
  {==}

def plug(a: G.Expr,v: S.Value) -> G.Expr:
  G.Let{N.type_pair(),a,F.plug(H.rest(H.section(A.program())),G.Abort{},width(v))}

def inject(+env: G.Env,+a: G.Expr,+v: S.Value,
           same: {G.expand(H.initial(H.section(A.program())),env) == a : G.Expr},
           run: {G.sizing(a,env) == v : S.Value}) ->
  {G.expand(H.section(A.program()),env) == plug(a,v) : G.Expr}:
  +n = N.type_pair()
  +k = H.section(A.program())
  +x = G.expand(H.initial(k),env)
  +r = H.rest(k)
  %Equal.sym(G.Expr,G.expand(k,env),G.Let{n,x,G.expand(r,G.extend_scope(n,x,env))},split(env)) :
    {_ == plug(a,v) : G.Expr}
  %Equal.sym(G.Expr,x,a,same) :
    {G.Let{n,_,G.expand(r,G.extend_scope(n,_,env))} == plug(a,v) : G.Expr}
  %Equal.sym(S.Value,G.sizing(a,env),v,run) :
    {G.Let{n,a,G.expand(r,G.Bind{n,_,env})} == plug(a,v) : G.Expr}
  %last(v,env) : {G.Let{n,a,G.expand(r,G.Bind{n,v,env})} == G.Let{n,a,_} : G.Expr}
  {==}

def budget(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,env: G.Env,a: G.Expr) -> S.Value:
  X.gate(P.input(xs,ys),X.kind(ys,i),A.size(S.Modulo{0n},xs,ys,i,env,a))

def sized(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+a: G.Expr) ->
  {G.sizing(F.plug(H.initial(H.section(A.program())),a,G.Abort{}),A.base(S.Modulo{0n},xs,ys,i,env)) ==
    budget(xs,ys,i,env,a) : S.Value}:
  {==}

def joined(+a: G.Expr,+v: S.Value) ->
  {H.replace(A.program(),plug(F.plug(H.initial(H.section(A.program())),a,G.Abort{}),v)) ==
    A.caller(a,width(v)) : G.Expr}:
  {==}
