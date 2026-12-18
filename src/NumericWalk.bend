import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./RowWalk.bend as Walk
import ./NumericRange.bend as NR

# Descend through the guards and both bindings of first.
def loop(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{x}: loop(x)
    case G.If{c,y,n}: loop(n)
    case G.Let{s,x,t}: loop(t)
    case _: t

def code(k: Nat) -> G.Expr:
  Walk.part(loop(C.tree()),k)

def push(v: S.Value,e: G.Env) -> G.Env:
  G.Bind{4n,v,e}

def trace(raw: Bool,n: Nat,+e: G.Env,v: S.Value,p: S.Policy) -> S.Value:
  match raw:
    case True{}:
      w = G.walk(n,4n,code(0n),code(1n),code(2n),code(3n),code(4n))
      G.execute(w,push(v,e),p)
    case False{}: M.scan(n,G.lookup(e,0n),G.lookup(e,1n),G.lookup(e,2n),S.word(2n),G.lookup(e,3n),v)

def policy(raw: Bool,p: S.Policy) -> S.Policy:
  match raw:
    case True{}: p
    case False{}: S.Exact{}

def table(e: G.Env) -> S.Value:
  S.member(G.lookup(e,0n),5n)

def width(e: G.Env) -> S.Value:
  S.member(G.lookup(e,2n),2n)

def step(+raw: Bool,+k: Nat,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,1n+k,e,v,p) ==
   NR.turn(table(e),G.lookup(e,1n),width(e),G.lookup(e,3n),v,policy(raw,p),trace(raw,k,push(v,e),NR.step(v,policy(raw,p)),p)) : S.Value}:
  match raw:
    case True{}: {==}
    case False{}: {==}

def walk(+n: Nat,+raw: Bool,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,n,e,v,p) == NR.run(n,table(e),G.lookup(e,1n),width(e),G.lookup(e,3n),v,policy(raw,p)) : S.Value}:
  match n:
    case 0n:
      match raw:
        case True{}: {==}
        case False{}: {==}
    case 1n+ +k:
      +q = policy(raw,p)
      ih = walk(k,raw,push(v,e),NR.step(v,q),p)
      %ih : {trace(raw,1n+k,e,v,p) == NR.turn(table(e),G.lookup(e,1n),width(e),G.lookup(e,3n),v,q,_) : S.Value}
      step(raw,k,e,v,p)
