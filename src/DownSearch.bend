import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./RowWalk.bend as Walk
import ./DownSweep.bend as DS

def trace(raw: Bool,n: Nat,+e: G.Env,v: S.Value,p: S.Policy) -> S.Value:
  match raw:
    case True{}: Walk.eval(n,e,v,p)
    case False{}: M.walk(n,G.lookup(e,0n),G.lookup(e,1n),v)

def policy(raw: Bool,p: S.Policy) -> S.Policy:
  match raw:
    case True{}: p
    case False{}: S.Exact{}

def table(e: G.Env) -> S.Value:
  S.member(G.lookup(e,0n),1n)

def step(+raw: Bool,+k: Nat,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,1n+k,e,v,p) ==
   DS.turn(table(e),G.lookup(e,1n),v,policy(raw,p),trace(raw,k,Walk.push(v,e),DS.step(v,policy(raw,p)),p)) : S.Value}:
  match raw:
    case True{}: {==}
    case False{}: {==}

def walk(+n: Nat,+raw: Bool,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,n,e,v,p) == DS.run(n,table(e),G.lookup(e,1n),v,policy(raw,p)) : S.Value}:
  match n:
    case 0n:
      match raw:
        case True{}: {==}
        case False{}: {==}
    case 1n+ +k:
      +q = policy(raw,p)
      ih = walk(k,raw,Walk.push(v,e),DS.step(v,q),p)
      %ih : {trace(raw,1n+k,e,v,p) == DS.turn(table(e),G.lookup(e,1n),v,q,_) : S.Value}
      step(raw,k,e,v,p)
