import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./RowWalk.bend as Walk
import ./NumericRange.bend as NR
import ./NumericForm.bend as NF

# The numeric type query as the first callee of a function with three
# parameters. Its record and type are bindings 3 and 4.
def loop(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{x}: loop(x)
    case G.If{c,y,n}: loop(n)
    case G.Let{s,x,t}: loop(t)
    case _: t

def code(k: Nat) -> G.Expr:
  Walk.part(loop(C.body1()),k)

def push(v: S.Value,e: G.Env) -> G.Env:
  G.Bind{7n,v,e}

def trace(raw: Bool,n: Nat,+e: G.Env,v: S.Value,p: S.Policy) -> S.Value:
  match raw:
    case True{}:
      w = G.walk(n,7n,code(0n),code(1n),code(2n),code(3n),code(4n))
      G.execute(w,push(v,e),p)
    case False{}: M.scan1(n,G.lookup(e,3n),G.lookup(e,4n),G.lookup(e,5n),S.word(2n),G.lookup(e,6n),v)

def policy(raw: Bool,p: S.Policy) -> S.Policy:
  match raw:
    case True{}: p
    case False{}: S.Exact{}

def table(e: G.Env) -> S.Value:
  S.member(G.lookup(e,3n),5n)

def width(e: G.Env) -> S.Value:
  S.member(G.lookup(e,5n),2n)

def step(+raw: Bool,+k: Nat,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,1n+k,e,v,p) ==
   NR.turn(table(e),G.lookup(e,4n),width(e),G.lookup(e,6n),v,policy(raw,p),trace(raw,k,push(v,e),NR.step(v,policy(raw,p)),p)) : S.Value}:
  match raw:
    case True{}: {==}
    case False{}: {==}

def walk(+n: Nat,+raw: Bool,+e: G.Env,+v: S.Value,+p: S.Policy) ->
  {trace(raw,n,e,v,p) == NR.run(n,table(e),G.lookup(e,4n),width(e),G.lookup(e,6n),v,policy(raw,p)) : S.Value}:
  match n:
    case 0n:
      match raw:
        case True{}: {==}
        case False{}: {==}
    case 1n+ +k:
      +q = policy(raw,p)
      ih = walk(k,raw,push(v,e),NR.step(v,q),p)
      %ih : {trace(raw,1n+k,e,v,p) == NR.turn(table(e),G.lookup(e,4n),width(e),G.lookup(e,6n),v,q,_) : S.Value}
      step(raw,k,e,v,p)

# The branch on the resolved type, in both source interpreters.
def branch(kind: S.Value,+x: Nat,+p: S.Policy) -> S.Value:
  S.choose(S.binary(S.Eq{},p,kind,S.word(10n)),S.promote(S.demote(S.f64(x))),S.f64(x))

def env(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+x: Nat,p: S.Policy) -> G.Env:
  +v = NF.row(xs,S.bits64(ty))
  G.Bind{6n,NF.first(v,p),G.Bind{6n,S.word(2n),G.Bind{5n,v,
    G.Bind{4n,S.word64(ty),G.Bind{3n,S.put(5n,S.table(xs),S.blank()),C.inputs(xs,ty,x)}}}}}

def raw(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+x: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ty,x),p) == branch(NF.run(xs,S.bits64(ty),p),x,p) : S.Value}:
  +id = S.bits64(ty)
  +v = NF.row(xs,id)
  %walk(1n+S.rows(xs),True{},env(xs,ty,x,p),NF.first(v,p),p) :
    {G.eval(C.tree(),C.inputs(xs,ty,x),p) == branch(NF.body(id,v,p,_),x,p) : S.Value}
  {==}

def model(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+x: Nat) ->
  {M.run(xs,ty,x) == branch(NF.run(xs,S.bits64(ty),S.Exact{}),x,S.Exact{}) : S.Value}:
  +p : S.Policy = S.Exact{}
  +id = S.bits64(ty)
  +v = NF.row(xs,id)
  %walk(1n+S.rows(xs),False{},env(xs,ty,x,p),NF.first(v,p),p) :
    {M.run(xs,ty,x) == branch(NF.body(id,v,p,_),x,p) : S.Value}
  {==}
