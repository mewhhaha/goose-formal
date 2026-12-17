import Base
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Semantics.bend as S

# Read the five syntactic components from the independent projection.
def part(t: G.Expr, k: Nat) -> G.Expr:
  match t:
    case G.Block{G.Let{slot,initial,G.Walk{r,t,s,test,stop,found,step,finish}}}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _:
      G.Abort{}

def body(k: Nat) -> G.Expr:
  part(L.body(),k)

def loop(n: Nat) -> G.Expr:
  G.walk(n,L.slot(),body(0n),body(1n),body(2n),body(3n),body(4n))

def read(env: G.Env, v: S.Value) -> S.Value:
  G.execute(body(3n),G.Bind{L.slot(),v,env},S.Exact{})

def round(+env: G.Env, +v: S.Value, next: S.Value) -> S.Value:
  +scope : G.Env = G.Bind{L.slot(),v,env}
  S.choose(G.execute(body(0n),scope,S.Exact{}),
    S.choose(G.execute(body(1n),scope,S.Exact{}),G.execute(body(2n),scope,S.Exact{}),
      S.seq(read(env,v),next)),G.execute(body(4n),scope,S.Exact{}))

def one(+n: Nat, +env: G.Env, +v: S.Value, p: S.Policy) ->
  {G.execute(loop(1n+n),G.Bind{L.slot(),v,env},p) ==
   round(env,v,G.execute(loop(n),G.Bind{L.slot(),read(env,v),G.Bind{L.slot(),v,env}},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(n),G.Bind{L.slot(),v,env},p) == L.cursor(n,env,v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,G.Bind{L.slot(),v,env},read(env,v),p) :
        {G.execute(loop(1n+k),G.Bind{L.slot(),v,env},p) == round(env,v,_) : S.Value}
      one(k,env,v,p)
