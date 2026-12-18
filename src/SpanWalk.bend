import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./LAWS.bend as L
import ./SpanInput.bend as F

# Recover each component of the checked traversal. The open step
# below verifies the bound slot, increment, two loads and both exits.
def section(tree: G.Expr, k: Nat) -> G.Expr:
  match tree:
    case G.Block{G.If{gate,exit,G.Span{source,slot,stop,found,finish}}}:
      match k:
        case 0n: G.Binary{S.SignedLt{},G.Name{slot},G.Length{G.Name{source}}}
        case 1n: stop
        case 2n: found
        case 3n: G.Compute{S.Plus{},False{},G.Name{slot},G.Integer{1n}}
        case _: finish
    case _: G.Abort{}

def body(n: Nat) -> G.Expr:
  +tree = C.tree()
  G.walk(n,L.cursor(),section(tree,0n),section(tree,1n),section(tree,2n),section(tree,3n),section(tree,4n))

def env(e: G.Env, v: S.Value) -> G.Env:
  G.Bind{L.cursor(),v,e}

def trace(raw: Bool,n: Nat,e: G.Env,v: S.Value,p: S.Policy) -> S.Value:
  match raw:
    case True{}: G.execute(body(n),env(e,v),p)
    case False{}: L.scan(n,e,v)

def policy(raw: Bool,p: S.Policy) -> S.Policy:
  match raw:
    case True{}: p
    case False{}: S.Exact{}

def step(+raw: Bool, +n: Nat, +e: G.Env, +v: S.Value, +p: S.Policy) ->
  {trace(raw,1n+n,e,v,p) ==
   F.decide(L.input(e),v,policy(raw,p),trace(raw,n,env(e,v),F.increment(v,policy(raw,p)),p)) : S.Value}:
  match raw p:
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} _: {==}

def empty(+raw: Bool, +e: G.Env, +v: S.Value, +p: S.Policy) ->
  {trace(raw,0n,e,v,p) == S.Fault{} : S.Value}:
  match raw:
    case True{}: {==}
    case False{}: {==}

def walk(+raw: Bool, +n: Nat, +e: G.Env, +v: S.Value, +p: S.Policy) ->
  {trace(raw,n,e,v,p) == F.run(n,L.input(e),v,policy(raw,p)) : S.Value}:
  match n:
    case 0n: empty(raw,e,v,p)
    case 1n+ +k:
      +q = policy(raw,p)
      ih = walk(raw,k,env(e,v),F.increment(v,q),p)
      %ih : {trace(raw,1n+k,e,v,p) == F.decide(L.input(e),v,q,_) : S.Value}
      step(raw,k,e,v,p)
