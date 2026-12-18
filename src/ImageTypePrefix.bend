import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./ImageTypeExpr.bend as X
import ./ImageTypeFrame.bend as A
import ./ImageTypeStages.bend as H

# Expand one lexical binding at a time. Each node equality is checked
# before expanding its continuation to keep kernel reduction bounded.
def let_scope(+node: G.Expr,+slot: Nat,+x: G.Expr,+r: G.Expr,+env: G.Env,+v: S.Value,+w: G.Expr,
              unpack: {node == G.Let{slot,x,r} : G.Expr},
              +same: {G.expand(x,env) == x : G.Expr},
              +value: {G.sizing(x,env) == v : S.Value},
              +here: {G.needs_expansion(r,False{}) == True{} : Bool},
              body: {G.expand(r,G.Bind{slot,v,env}) == w : G.Expr}) ->
  {G.expand(node,env) == G.Let{slot,x,w} : G.Expr}:
  %Equal.sym(G.Expr,node,G.Let{slot,x,r},unpack) : {G.expand(_,env) == G.Let{slot,x,w} : G.Expr}
  %Equal.sym(G.Expr,G.expand(x,env),x,same) :
    {G.Let{slot,_,Bool.pick(G.Expr,G.needs_expansion(r,False{}),G.expand(r,G.extend_scope(slot,_,env)),G.expand(r,env))} ==
     G.Let{slot,x,w} : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(r,False{}),True{},here) :
    {G.Let{slot,x,Bool.pick(G.Expr,_,G.expand(r,G.extend_scope(slot,x,env)),G.expand(r,env))} ==
     G.Let{slot,x,w} : G.Expr}
  %Equal.sym(S.Value,G.sizing(x,env),v,value) :
    {G.Let{slot,x,G.expand(r,G.Bind{slot,_,env})} == G.Let{slot,x,w} : G.Expr}
  %body : {G.Let{slot,x,G.expand(r,G.Bind{slot,v,env})} == G.Let{slot,x,_} : G.Expr}
  {==}

def step(+node: G.Expr,+c: G.Expr,+yes: G.Expr,+r: G.Expr,+env: G.Env,+w: G.Expr,
         unpack: {node == G.If{c,yes,r} : G.Expr},
         +test: {G.expand(c,env) == c : G.Expr},
         +early: {G.expand(yes,env) == yes : G.Expr},
         body: {G.expand(r,env) == w : G.Expr}) ->
  {G.expand(node,env) == G.If{c,yes,w} : G.Expr}:
  %Equal.sym(G.Expr,node,G.If{c,yes,r},unpack) : {G.expand(_,env) == G.If{c,yes,w} : G.Expr}
  %test : {G.expand(G.If{c,yes,r},env) == G.If{_,yes,w} : G.Expr}
  %early : {G.expand(G.If{c,yes,r},env) == G.If{G.expand(c,env),_,w} : G.Expr}
  %body : {G.expand(G.If{c,yes,r},env) == G.If{G.expand(c,env),G.expand(yes,env),_} : G.Expr}
  {==}

def test(e: G.Expr) -> G.Expr:
  match e:
    case G.If{c,_,_}: c
    case _: G.Abort{}

def yes(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,y,_}: y
    case _: G.Abort{}

def no(e: G.Expr) -> G.Expr:
  match e:
    case G.If{_,_,z}: z
    case _: G.Abort{}

def start(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{x}: x
    case _: G.Abort{}

def tail(e: G.Expr) -> G.Expr:
  H.rest(H.rest(no(H.rest(no(start(e))))))

def end(+env: G.Env,+v: G.Expr,body: {G.expand(H.section(N.classify()),env) == v : G.Expr}) ->
  {G.expand(tail(N.classify()),env) == tail(H.replace(N.classify(),v)) : G.Expr}:
  %body : {G.expand(tail(N.classify()),env) == tail(H.replace(N.classify(),_)) : G.Expr}
  {==}

def finish(+node: G.Expr,+env: G.Env,+scope: G.Env,+v: G.Expr,
           same: {node == tail(N.classify()) : G.Expr},layout: {env == scope : G.Env},
           body: {G.expand(H.section(N.classify()),scope) == v : G.Expr}) ->
  {G.expand(node,env) == tail(H.replace(N.classify(),v)) : G.Expr}:
  %Equal.sym(G.Expr,node,tail(N.classify()),same) : {G.expand(_,env) == tail(H.replace(N.classify(),v)) : G.Expr}
  %Equal.sym(G.Env,env,scope,layout) : {G.expand(tail(N.classify()),_) == tail(H.replace(N.classify(),v)) : G.Expr}
  end(scope,v,body)

def prefix(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+z: G.Expr,
           body: {G.expand(H.section(N.classify()),A.base(S.Modulo{0n},xs,ys,i,env)) == z : G.Expr}) ->
  {G.expand(start(N.classify()),A.input(xs,ys,i,env)) == start(H.replace(N.classify(),z)) : G.Expr}:
  +m : S.Policy = S.Modulo{0n}
  +e = A.input(xs,ys,i,env)
  +a = start(N.classify())
  +b = no(a)
  +c = H.rest(b)
  +d = no(c)
  +f = H.rest(d)
  +r = H.replace(N.classify(),z)
  +h = X.read(m,ys,i)
  +k = X.kind(ys,i)
  +j : G.Env = G.Bind{N.type_hit(),h,e}
  +l : G.Env = G.Bind{N.type_kind(),k,j}
  +w = tail(r)
  +u : G.Expr = G.Let{N.type_answer(),H.initial(f),w}
  +t : G.Expr = G.Let{N.type_kind(),H.initial(d),u}
  +s : G.Expr = G.If{test(c),yes(c),t}
  +p : G.Expr = G.Let{N.type_hit(),H.initial(b),s}
  step(a,test(a),yes(a),b,e,p,{==},{==},{==},
    let_scope(b,N.type_hit(),H.initial(b),c,e,h,s,{==},{==},{==},{==},
    step(c,test(c),yes(c),d,j,t,{==},{==},{==},
    let_scope(d,N.type_kind(),H.initial(d),f,j,k,u,{==},{==},{==},{==},
    let_scope(f,N.type_answer(),H.initial(f),H.rest(f),l,S.bit(False{}),w,{==},{==},{==},{==},
    finish(H.rest(f),G.Bind{N.type_answer(),S.bit(False{}),l},A.base(m,xs,ys,i,env),z,{==},{==},body))))))

def begin(+node: G.Expr,+e: G.Expr,+env: G.Env,+v: G.Expr,unpack: {node == G.Block{e} : G.Expr},ok: {G.needs_expansion(e,True{}) == True{} : Bool},
          same: {G.expand(e,env) == v : G.Expr}) ->
  {G.prepare(node,env) == G.Block{v} : G.Expr}:
  %Equal.sym(G.Expr,node,G.Block{e},unpack) : {G.prepare(_,env) == G.Block{v} : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(e,True{}),True{},ok) :
    {Bool.pick(G.Expr,_,G.expand(G.Block{e},env),G.Block{e}) == G.Block{v} : G.Expr}
  %same : {G.expand(G.Block{e},env) == G.Block{_} : G.Expr}
  {==}

def outer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+z: G.Expr,
          body: {G.expand(H.section(N.classify()),A.base(S.Modulo{0n},xs,ys,i,env)) == z : G.Expr}) ->
  {G.prepare(N.classify(),A.input(xs,ys,i,env)) == H.replace(N.classify(),z) : G.Expr}:
  begin(N.classify(),start(N.classify()),A.input(xs,ys,i,env),start(H.replace(N.classify(),z)),{==},{==},
    prefix(xs,ys,i,env,z,body))
