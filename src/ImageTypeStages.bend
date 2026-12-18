import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./ImageTypeExpr.bend as X
import ./SizePlan.bend as P
import ./ImageAgreement.bend as Y
import ./ImageTypeFrame.bend as A
import ./QueryAgreement.bend as Q

# The two recursive calls occur on either side of one shared
# initializer. Name the pieces so no reduction needs to inline
# the first recursive program while proving the second's budget.
def section(tree: G.Expr) -> G.Expr:
  match tree:
    case G.Block{G.If{_,_,G.Let{_,_,G.If{_,_,G.Let{_,_,G.Let{_,_,G.Let{_,G.Share{G.If{_,_,z}},_}}}}}}}: z
    case _: G.Abort{}

def replace(tree: G.Expr,v: G.Expr) -> G.Expr:
  match tree:
    case G.Block{G.If{a,b,G.Let{i,c,G.If{d,e,G.Let{j,f,G.Let{k,g,G.Let{l,G.Share{G.If{h,t,_}},w}}}}}}}:
      G.Block{G.If{a,b,G.Let{i,c,G.If{d,e,G.Let{j,f,G.Let{k,g,G.Let{l,G.Share{G.If{h,t,v}},w}}}}}}}
    case _: G.Abort{}

def initial(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,v,_}: v
    case _: G.Abort{}

def rest(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{_,_,z}: z
    case _: G.Abort{}

def first(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.expand(initial(section(N.classify())),A.base(S.Modulo{0n},xs,ys,i,env)) ==
    A.plug(initial(section(N.classify())),Q.tree(1n+S.rows(ys),1n+S.rows(xs)),G.Abort{}) : G.Expr}:
  {==}

def width(+v: S.Value) -> G.Expr:
  Y.emitted(S.visits(S.member(S.second(v),5n)),S.visits(S.member(S.second(v),4n)))

def last(+v: S.Value,+env: G.Env) ->
  {G.expand(rest(section(N.classify())),G.Bind{N.type_pair(),v,env}) ==
    A.plug(rest(section(N.classify())),G.Abort{},width(v)) : G.Expr}:
  {==}

def split(+env: G.Env) ->
  {G.expand(section(N.classify()),env) ==
    G.Let{N.type_pair(),G.expand(initial(section(N.classify())),env),G.expand(rest(section(N.classify())),G.extend_scope(N.type_pair(),G.expand(initial(section(N.classify())),env),env))} : G.Expr}:
  {==}

def plug(a: G.Expr,v: S.Value) -> G.Expr:
  G.Let{N.type_pair(),a,A.plug(rest(section(N.classify())),G.Abort{},width(v))}

def inject(+env: G.Env,+a: G.Expr,+v: S.Value,
           same: {G.expand(initial(section(N.classify())),env) == a : G.Expr},
           run: {G.sizing(a,env) == v : S.Value}) ->
  {G.expand(section(N.classify()),env) == plug(a,v) : G.Expr}:
  +n = N.type_pair()
  +k = section(N.classify())
  +x = G.expand(initial(k),env)
  +r = rest(k)
  %Equal.sym(G.Expr,G.expand(k,env),G.Let{n,x,G.expand(r,G.extend_scope(n,x,env))},split(env)) :
    {_ == plug(a,v) : G.Expr}
  %Equal.sym(G.Expr,x,a,same) :
    {G.Let{n,_,G.expand(r,G.extend_scope(n,_,env))} == plug(a,v) : G.Expr}
  %Equal.sym(S.Value,G.sizing(a,env),v,run) :
    {G.Let{n,a,G.expand(r,G.Bind{n,_,env})} == plug(a,v) : G.Expr}
  %last(v,env) : {G.Let{n,a,G.expand(r,G.Bind{n,v,env})} == G.Let{n,a,_} : G.Expr}
  {==}

def budget(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,env: G.Env,a: G.Expr) -> S.Value:
  X.gate(P.input(xs,ys),X.kind(ys,i),A.child(S.Modulo{0n},xs,ys,i,env,a))

def sized(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+a: G.Expr) ->
  {G.sizing(A.plug(initial(section(N.classify())),a,G.Abort{}),A.base(S.Modulo{0n},xs,ys,i,env)) ==
    budget(xs,ys,i,env,a) : S.Value}:
  {==}

def joined(+a: G.Expr,+v: S.Value) ->
  {replace(N.classify(),plug(A.plug(initial(section(N.classify())),a,G.Abort{}),v)) ==
    A.caller(a,width(v)) : G.Expr}:
  {==}
