import Base
import ./Capture.bend as T
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S

# The same proof applies to a cursor walk regardless of the guard
# and link expression. The source equality below checks the rest of the
# syntax, including the initial value and the absence of an early exit.
def parts(e: G.Expr, test: Bool) -> G.Expr:
  match e:
    case G.Block{G.Let{slot,init,G.Walk{r,t,s,guard,stop,found,load,finish}}}:
      Bool.pick(G.Expr,test,guard,load)
    case _:
      G.Abort{}

def loop(n: Nat) -> G.Expr:
  G.walk(n,2n,parts(T.tree(),True{}),G.Boolean{False{}},G.Abort{},
    parts(T.tree(),False{}),G.Return{G.Name{2n}})

def read(env: G.Env, v: S.Value) -> S.Value:
  G.execute(parts(T.tree(),False{}),G.Bind{2n,v,env},S.Exact{})

def round(+env: G.Env, +v: S.Value, next: S.Value) -> S.Value:
  S.choose(G.execute(parts(T.tree(),True{}),G.Bind{2n,v,env},S.Exact{}),
    S.seq(read(env,v),next),v)

def one(+n: Nat, +env: G.Env, +v: S.Value, p: S.Policy) ->
  {G.execute(loop(1n+n),G.Bind{2n,v,env},p) ==
   round(env,v,G.execute(loop(n),G.Bind{2n,read(env,v),G.Bind{2n,v,env}},p)) : S.Value}:
  match p:
    case S.Exact{}:
      {==}
    case S.Modulo{m}:
      {==}

def translate(n: Nat, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(n),G.Bind{2n,v,env},p) == Model.walk(n,G.lookup(env,0n),G.lookup(env,1n),v) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      %translate(k,G.Bind{2n,v,env},read(env,v),p) :
        {G.execute(loop(1n+k),G.Bind{2n,v,env},p) == round(env,v,_) : S.Value}
      one(k,env,v,p)
