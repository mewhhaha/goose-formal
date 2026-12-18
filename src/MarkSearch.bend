import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./RowWalk.bend as Walk
import ./DownSweep.bend as DS
import ./LastMark.bend as D
import ./LAWS.bend as L
import ./Capture.bend as C

def trace(raw: Bool,n: Nat,+e: G.Env,v: S.Value,p: S.Policy) -> S.Value:
  match raw:
    case True{}: Walk.eval(n,e,v,p)
    case False{}: M.walk(n,G.lookup(e,0n),G.lookup(e,1n),v)

def policy(raw: Bool,p: S.Policy) -> S.Policy:
  match raw:
    case True{}: p
    case False{}: S.Exact{}

def table(e: G.Env) -> S.Value:
  S.member(G.lookup(e,0n),244n)

def step(+raw: Bool,+k: Nat,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,1n+k,e,v,p) ==
   D.turn(table(e),G.lookup(e,1n),v,L.column(),policy(raw,p),trace(raw,k,Walk.push(v,e),DS.step(v,policy(raw,p)),p)) : S.Value}:
  match raw:
    case True{}: {==}
    case False{}: {==}

def walk(+n: Nat,+raw: Bool,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,n,e,v,p) == D.run(n,table(e),G.lookup(e,1n),v,L.column(),policy(raw,p)) : S.Value}:
  match n:
    case 0n:
      match raw:
        case True{}: {==}
        case False{}: {==}
    case 1n+ +k:
      +q = policy(raw,p)
      ih = walk(k,raw,Walk.push(v,e),DS.step(v,q),p)
      %ih : {trace(raw,1n+k,e,v,p) == D.turn(table(e),G.lookup(e,1n),v,L.column(),q,_) : S.Value}
      step(raw,k,e,v,p)

def raw(+xs: List<&2,List<&2,Nat>>,+key: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,key),p) == D.start(xs,S.bits64(key),L.column(),p) : S.Value}:
  +i = DS.step(S.word(S.rows(xs)),p)
  %walk(1n+S.rows(xs),True{},C.inputs(xs,key),i,p) :
    {G.eval(C.tree(),C.inputs(xs,key),p) == S.seq(i,_) : S.Value}
  {==}

def model(+xs: List<&2,List<&2,Nat>>,+key: Nat) ->
  {M.run(xs,key) == D.start(xs,S.bits64(key),L.column(),S.Exact{}) : S.Value}:
  +i = DS.step(S.word(S.rows(xs)),S.Exact{})
  %walk(1n+S.rows(xs),False{},C.inputs(xs,key),i,S.Exact{}) :
    {M.run(xs,key) == S.seq(i,_) : S.Value}
  {==}
