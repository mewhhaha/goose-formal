import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./ByteCursor.bend as B
import ./DecimalRun.bend as R
import ./DecimalScan.bend as D
import ./Signed.bend as Z
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

# The checked loop body, with its four locals read from any environment.
def body(tree: G.Expr) -> G.Expr:
  match tree:
    case G.Block{G.Let{a,x,G.Let{b,y,G.Across{source,inner}}}}: inner
    case _: G.Abort{}

def loop(n: Nat) -> G.Expr:
  G.descend(n,0n,body(C.tree()))

def next(+e: G.Env, +p: S.Policy) -> G.Env:
  +xs = G.lookup(e,0n)
  +v = G.lookup(e,1n)
  +d = D.digit(p,xs,v)
  G.Bind{1n,D.moved(p,v),G.Bind{3n,D.grown(p,G.lookup(e,3n),d),G.Bind{4n,d,e}}}

def raw(+n: Nat, +e: G.Env, +p: S.Policy) ->
  {G.execute(loop(n),e,p) == D.trip(n,p,G.lookup(e,0n),G.lookup(e,2n),G.lookup(e,1n),G.lookup(e,3n)) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      +xs = G.lookup(e,0n)
      +v = G.lookup(e,1n)
      +n = G.lookup(e,3n)
      ih = raw(k,next(e,p),p)
      %ih : {G.execute(loop(1n+k),e,p) == D.step(p,xs,G.lookup(e,2n),v,n,_) : S.Value}
      {==}

def model(+n: Nat, +xs: S.Value, +v: S.Value, +start: S.Value, +t: S.Value) ->
  {Model.trip(n,xs,v,start,t) == D.trip(n,S.Exact{},xs,start,v,t) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      ih = model(k,xs,D.moved(p,v),start,D.grown(p,t,D.digit(p,xs,v)))
      %ih : {Model.trip(1n+k,xs,v,start,t) == D.step(p,xs,start,v,t,_) : S.Value}
      {==}

def start(+xs: List<&2,Nat>, +pos: Nat, +p: S.Policy) -> S.Value:
  +v = S.word64(pos)
  D.trip(1n+S.count(xs),p,S.view(xs),v,v,S.word(0n))

def evaluated(+xs: List<&2,Nat>, +pos: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,pos),p) == start(xs,pos,p) : S.Value}:
  +v = S.word64(pos)
  raw(1n+S.count(xs),G.Bind{3n,S.word(0n),G.Bind{2n,v,C.inputs(xs,pos)}},p)

def modeled(+xs: List<&2,Nat>, +pos: Nat) -> {Model.run(xs,pos) == start(xs,pos,S.Exact{}) : S.Value}:
  +v = S.word64(pos)
  model(1n+S.count(xs),S.view(xs),v,v,S.word(0n))

def translation(+xs: List<&2,Nat>, +pos: Nat) ->
  {Model.run(xs,pos) == G.eval(C.tree(),C.inputs(xs,pos),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,pos),S.Exact{}),start(xs,pos,S.Exact{}),evaluated(xs,pos,S.Exact{})) :
    {Model.run(xs,pos) == _ : S.Value}
  modeled(xs,pos)

def Laws.read_decimal(xs,pos,allowed):
  +v = S.bits64(pos)
  %Equal.sym(S.Value,Model.run(xs,pos),start(xs,pos,S.Exact{}),modeled(xs,pos)) :
    {_ == S.Good{Laws.expected(xs,pos)} : S.Value}
  R.number(xs,v,B.sign(Z.high(63n,v),v,allowed))

def Safety.total(xs,pos,allowed):
  (Laws.expected(xs,pos),Laws.read_decimal(xs,pos,allowed))

def Safety.satisfiable():
  (Nil{},(0n,{==}))
