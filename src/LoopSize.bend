import Base
import ./Goose.bend as G
import ./Semantics.bend as S

# Size the loops of a captured tree one binding at a time. Evaluating the
# whole expansion at once copies every earlier binding into the scope of
# each later one, which the kernel can't afford for a loop inside a caller.
def size(+e: G.Expr,+env: G.Env) -> G.Expr: G.unfold(1n+G.nesting(),False{},e,env)

def prepared(+e: G.Expr,+env: G.Env,+out: G.Expr,need: {G.needs_expansion(e,True{}) == True{} : Bool},same: {size(e,env) == out : G.Expr}) ->
  {G.prepare(e,env) == out : G.Expr}:
  %same : {G.prepare(e,env) == _ : G.Expr}
  %need : {G.prepare(e,env) == Bool.pick(G.Expr,_,size(e,env),e) : G.Expr}
  {==}

def bound(+s: Nat,+x: G.Expr,+rest: G.Expr,+env: G.Env,+out: G.Expr,plain: {size(x,env) == x : G.Expr},
    need: {G.needs_expansion(rest,False{}) == True{} : Bool},same: {size(rest,G.extend_scope(s,x,env)) == out : G.Expr}) ->
  {size(G.Let{s,x,rest},env) == G.Let{s,x,out} : G.Expr}:
  +code = size(G.Let{s,x,rest},env)
  %same : {code == G.Let{s,x,_} : G.Expr}
  %plain : {code == G.Let{s,_,size(rest,G.extend_scope(s,_,env))} : G.Expr}
  %need : {code == G.Let{s,size(x,env),Bool.pick(G.Expr,Bool.or(False{},_),size(rest,G.extend_scope(s,size(x,env),env)),size(rest,env))} : G.Expr}
  {==}

def tested(+c: G.Expr,+yes: G.Expr,+no: G.Expr,+env: G.Env,+on: G.Expr,+off: G.Expr,plain: {size(c,env) == c : G.Expr},
    same: {size(yes,env) == on : G.Expr},also: {size(no,env) == off : G.Expr}) -> {size(G.If{c,yes,no},env) == G.If{c,on,off} : G.Expr}:
  +code = size(G.If{c,yes,no},env)
  %plain : {code == G.If{_,on,off} : G.Expr}
  %same : {code == G.If{size(c,env),_,off} : G.Expr}
  %also : {code == G.If{size(c,env),size(yes,env),_} : G.Expr}
  {==}

def blocked(+x: G.Expr,+env: G.Env,+out: G.Expr,same: {size(x,env) == out : G.Expr}) -> {size(G.Block{x},env) == G.Block{out} : G.Expr}:
  %same : {size(G.Block{x},env) == G.Block{_} : G.Expr}
  {==}

def updated(+i: Nat,+j: Nat,+k: Nat,+x: G.Expr,+env: G.Env,+out: G.Expr,same: {size(x,env) == out : G.Expr}) ->
  {size(G.Update{i,j,G.Call{k,x}},env) == G.Update{i,j,G.Call{k,out}} : G.Expr}:
  %same : {size(G.Update{i,j,G.Call{k,x}},env) == G.Update{i,j,G.Call{k,_}} : G.Expr}
  {==}

def across(+s: Nat,+x: G.Expr,+env: G.Env,+v: S.Value,+out: G.Expr,held: {G.lookup(env,s) == v : S.Value},same: {size(x,env) == out : G.Expr}) ->
  {size(G.Across{s,x},env) == G.Expanded{G.descend(S.visits(v),0n,out)} : G.Expr}:
  %same : {size(G.Across{s,x},env) == G.Expanded{G.descend(S.visits(v),0n,_)} : G.Expr}
  %held : {size(G.Across{s,x},env) == G.Expanded{G.descend(S.visits(_),0n,size(x,env))} : G.Expr}
  {==}
