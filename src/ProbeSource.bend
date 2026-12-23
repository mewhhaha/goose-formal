import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./ProbeWalk.bend as W
import ./Semantics.bend as S

# Compare the two projections one iteration at a time. Bindings inside
# the loop have to be local, even on an iteration that returns early.
def loop(n: Nat) -> G.Expr:
  G.walk(n,6n,G.Boolean{True{}},
    G.Let{7n,G.Column{G.Member{0n,6n},G.Pair{G.Name{6n},G.Integer{0n}}},
      G.Binary{S.Or{},G.Binary{S.Eq{},G.Name{7n},G.Integer{0n}},
        G.Binary{S.Eq{},G.Widen32{G.Column{G.Member{0n,8n},G.Pair{
          G.Widen32{G.Compute32{S.Minus{},G.Name{7n},G.Integer{1n}}},G.Integer{0n}}}},G.Name{1n}}}},
    G.Block{G.Return{G.Name{6n}}},
    G.Binary{S.BitAnd{64n},G.Compute{S.Plus{},False{},G.Name{6n},G.Integer{1n}},G.Name{2n}},G.Abort{})

def translate(n: Nat, +env: G.Env, +v: S.Value, +policy: S.Policy) ->
  {G.execute(loop(n),G.Bind{6n,v,env},policy) ==
   W.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),v,policy) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      +p = G.lookup(env,0n)
      +id = G.lookup(env,1n)
      +m = G.lookup(env,2n)
      %translate(k,G.Bind{6n,v,env},W.step(m,v,policy),policy) :
        {G.execute(loop(1n+k),G.Bind{6n,v,env},policy) == W.round(p,id,m,v,policy,_) : S.Value}
      {==}

def exact(n: Nat, +p: S.Value, +id: S.Value, +m: S.Value, +v: S.Value) ->
  {Model.walk(n,p,id,m,v) == W.walk(n,p,id,m,v,S.Exact{}) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      %exact(k,p,id,m,W.step(m,v,S.Exact{})) :
        {Model.walk(1n+k,p,id,m,v) == W.round(p,id,m,v,S.Exact{},_) : S.Value}
      {==}

def opened(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +policy: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),policy) ==
   S.bind(W.mask(S.rows(xs),policy),+m =>
     S.bind(W.bucket(S.bits64(id),m),+v =>
       G.execute(loop(1n+S.rows(xs)),G.Bind{6n,v,G.Bind{2n,m,C.inputs(xs,ys,id)}},policy))) : S.Value}:
  match policy:
    case S.Exact{}:
      {==}
    case S.Modulo{modulus}:
      {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +policy: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),policy) ==
   W.start(1n+S.rows(xs),W.root(xs,ys),S.bits64(id),W.mask(S.rows(xs),policy),policy) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +env = C.inputs(xs,ys,id)
  +m = W.mask(S.rows(xs),policy)
  +v = W.bucket(S.bits64(id),m)
  %translate(n,G.Bind{2n,m,env},v,policy) :
    {G.eval(C.tree(),env,policy) == S.seq(m,S.seq(v,_)) : S.Value}
  opened(xs,ys,id,policy)

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat) ->
  {Model.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +p = W.root(xs,ys)
  +x = S.bits64(id)
  +m = W.mask(S.rows(xs),S.Exact{})
  +v = W.bucket(x,m)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}),W.start(n,p,x,m,S.Exact{}),
     source(xs,ys,id,S.Exact{})) : {Model.run(xs,ys,id) == _ : S.Value}
  %exact(n,p,S.word(x),m,v) : {Model.run(xs,ys,id) == S.seq(m,S.seq(v,_)) : S.Value}
  {==}
