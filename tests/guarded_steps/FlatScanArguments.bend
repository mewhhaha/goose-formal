import Base
import ./FlatScanEntry.bend as E
import ./FlatScanField.bend as A
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TailRule.bend as K

# Each reference query gets the current record and the element key
# read from that same record. Its two parameter slots are private.
def call(index: Nat,owner: Nat,key: Nat,body: G.Expr) -> G.Expr:
  G.Call{index,G.Let{owner,G.Name{0n},G.Let{key,A.column(5n,34n,1n),body}}}

def given(owner: Nat,key: Nat,r: S.Value,i: Nat,env: G.Env) -> G.Env:
  G.Bind{key,S.word(i),G.Bind{owner,r,env}}

def args(+xs: K.Rows(),+ys: K.Rows(),+k: Nat,+i: Nat,+env: G.Env,+p: S.Policy,+body: G.Expr,
         +index: Nat,+owner: Nat,+key: Nat,
         actual: {G.lookup(env,0n) == E.record(xs,ys) : S.Value},
         previous: {G.lookup(G.Bind{owner,E.record(xs,ys),env},0n) == E.record(xs,ys) : S.Value},
         field: {G.lookup(G.Bind{owner,E.record(xs,ys),env},34n) == S.word(k) : S.Value},
         read: {A.element(E.record(xs,ys),S.word(k)) == S.word(i) : S.Value}) ->
  {G.execute(call(index,owner,key,body),env,p) == G.execute(body,given(owner,key,E.record(xs,ys),i,env),p) : S.Value}:
  +r = E.record(xs,ys)
  +out = G.execute(body,given(owner,key,r,i,env),p)
  +next : G.Expr = G.Let{key,A.column(5n,34n,1n),body}
  +base : G.Env = G.Bind{owner,r,env}
  %Equal.sym(S.Value,G.lookup(env,0n),r,actual) :
    {S.bind(_,+v => G.execute(next,G.Bind{owner,v,env},p)) == out : S.Value}
  %Equal.sym(S.Value,G.lookup(base,0n),r,previous) :
    {S.bind(A.element(_,G.lookup(base,34n)),+v => G.execute(body,G.Bind{key,v,base},p)) == out : S.Value}
  %Equal.sym(S.Value,G.lookup(base,34n),S.word(k),field) :
    {S.bind(A.element(r,_),+v => G.execute(body,G.Bind{key,v,base},p)) == out : S.Value}
  %Equal.sym(S.Value,A.element(r,S.word(k)),S.word(i),read) :
    {S.bind(_,+v => G.execute(body,G.Bind{key,v,base},p)) == out : S.Value}
  {==}

# All recursive model calls use the dimensions of their own receiver.
def plan(+r: S.Value) -> S.Schedule:
  S.schedule(S.visits(S.member(r,5n)),S.visits(S.member(r,4n)))

# Compare the prepared syntax and parameter bindings before forcing
# the recursive query. Its policy comes from the outer caller.
def ready(+tree: G.Expr,+scope: G.Env,+p: S.Policy,+out: S.Value,+body: G.Expr,+env: G.Env,
          code: {G.Block{G.Expanded{tree}} == body : G.Expr},args: {scope == env : G.Env},
          done: {G.execute(tree,scope,p) == out : S.Value}) ->
  {G.execute(body,env,p) == out : S.Value}:
  %code : {G.execute(_,env,p) == out : S.Value}
  %args : {G.execute(tree,_,p) == out : S.Value}
  done
