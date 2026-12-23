import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./RootCopy.bend as P

def test() -> G.Expr: P.gate(P.walk(C.tree()))
def body() -> G.Expr: P.step(P.walk(C.tree()))

def turn(+env: G.Env, +later: S.Value) -> S.Value:
  +value = G.execute(body(),env,S.Exact{})
  S.choose(G.execute(test(),env,S.Exact{}),S.seq(value,S.seq(S.second(value),S.seq(S.first(value),later))),G.lookup(env,0n))

def relayed(n: Nat, +env: G.Env, +x: S.Value, +y: S.Value) ->
  {Model.relay1959_6(n,G.lookup(env,0n),G.lookup(env,1n),x,y,G.lookup(env,7n),G.lookup(env,12n)) ==
   G.execute(G.relay(n,0n,12n,25n,test(),body()),env,S.Exact{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +value = G.execute(body(),env,S.Exact{})
      +next : G.Env = G.Bind{0n,S.first(value),G.Bind{12n,S.second(value),G.Bind{25n,value,env}}}
      %relayed(k,next,x,y) :
        {Model.relay1959_6(1n+k,G.lookup(env,0n),G.lookup(env,1n),x,y,G.lookup(env,7n),G.lookup(env,12n)) == turn(env,_) : S.Value}
        {==}

# The decisions before the walk.
def frame(+owner: S.Value, +a: S.Value, +b: S.Value, +own: S.Value, +shared: S.Value, +rest: S.Value) -> S.Value:
  S.seq(own,S.choose(S.binary(S.SignedLt{},S.Exact{},own,S.word(0n)),owner,
    S.seq(shared,S.choose(S.binary(S.Eq{},S.Exact{},shared,own),owner,
      rest))))

def outer(+owner: S.Value, +a: S.Value, +b: S.Value, +later: S.Value) -> S.Value:
  +source = Model.fn64866(owner,b)
  +target = Model.fn64866(owner,a)
  frame(owner,a,b,source,target,S.choose(S.binary(S.SignedLt{},S.Exact{},target,S.word(0n)),Model.fn64921(owner,a,source),S.seq(source,later)))

def scope(+owner: S.Value, +a: S.Value, +b: S.Value) -> G.Env:
  +source = Model.fn64866(owner,b)
  G.Bind{12n,source,G.Bind{7n,Model.fn64866(owner,a),G.Bind{6n,source,G.Bind{2n,b,G.Bind{1n,a,G.Bind{0n,owner,G.EmptyEnv{}}}}}}}

def receiver(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(10n,S.table(rows),S.put(11n,S.table(xs),S.put(12n,S.table(ys),S.blank())))

def modelled(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat) ->
  {Model.run(rows,xs,ys,p,q) == outer(receiver(rows,xs,ys),S.word64(p),S.word64(q),
     Model.relay1959_6(1n+S.rows(rows),receiver(rows,xs,ys),S.word64(p),S.word64(q),Model.fn64866(receiver(rows,xs,ys),S.word64(q)),
       Model.fn64866(receiver(rows,xs,ys),S.word64(p)),Model.fn64866(receiver(rows,xs,ys),S.word64(q)))) : S.Value}:
  {==}

def rounds(+rows: List<&2,List<&2,Nat>>) -> G.Expr:
  G.relay(1n+S.rows(rows),0n,12n,25n,test(),body())

def plain(+owner: S.Value, +a: S.Value, +b: S.Value) -> G.Env:
  G.Bind{2n,b,G.Bind{1n,a,G.Bind{0n,owner,G.EmptyEnv{}}}}

# Only the walk is unrolled.
def unrolled(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: S.Value, +b: S.Value) ->
  {G.prepare(C.tree(),plain(receiver(rows,xs,ys),a,b)) == P.plant(C.tree(),rounds(rows)) : G.Expr}:
  {==}

def reached(+walk: G.Expr, +owner: S.Value, +a: S.Value, +b: S.Value) ->
  {outer(owner,a,b,G.execute(walk,scope(owner,a,b),S.Exact{})) == G.execute(P.plant(C.tree(),walk),plain(owner,a,b),S.Exact{}) : S.Value}:
  {==}

def joined(+a: S.Value, +b: S.Value, +c: S.Value, one: {a == b : S.Value}, two: {b == c : S.Value}) -> {a == c : S.Value}:
  Equal.trans(S.Value,a,b,c,one,two)

def swapped(+x: S.Value, +y: S.Value, +owner: S.Value, +a: S.Value, +b: S.Value, +goal: S.Value,
            same: {x == y : S.Value}, rest: {outer(owner,a,b,y) == goal : S.Value}) -> {outer(owner,a,b,x) == goal : S.Value}:
  %Equal.sym(S.Value,x,y,same) : {outer(owner,a,b,_) == goal : S.Value}
    rest

def evaluated(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: S.Value, +b: S.Value) ->
  {G.execute(P.plant(C.tree(),rounds(rows)),plain(receiver(rows,xs,ys),a,b),S.Exact{}) == G.eval(C.tree(),plain(receiver(rows,xs,ys),a,b),S.Exact{}) : S.Value}:
  +env = plain(receiver(rows,xs,ys),a,b)
  %unrolled(rows,xs,ys,a,b) : {G.execute(_,env,S.Exact{}) == G.eval(C.tree(),env,S.Exact{}) : S.Value}
    {==}

def loop(+rows: List<&2,List<&2,Nat>>, +owner: S.Value, +a: S.Value, +b: S.Value) -> S.Value:
  +source = Model.fn64866(owner,b)
  Model.relay1959_6(1n+S.rows(rows),owner,a,b,source,Model.fn64866(owner,a),source)

def looped(+rows: List<&2,List<&2,Nat>>, +owner: S.Value, +a: S.Value, +b: S.Value) ->
  {loop(rows,owner,a,b) == G.execute(rounds(rows),scope(owner,a,b),S.Exact{}) : S.Value}:
  relayed(1n+S.rows(rows),scope(owner,a,b),b,Model.fn64866(owner,b))

def modelled_loop(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat) ->
  {Model.run(rows,xs,ys,p,q) == outer(receiver(rows,xs,ys),S.word64(p),S.word64(q),loop(rows,receiver(rows,xs,ys),S.word64(p),S.word64(q))) : S.Value}:
  modelled(rows,xs,ys,p,q)

# Exchange the spelling of the inputs before anything runs.
def spelled(+run: S.Value, +env: G.Env, +other: G.Env, same: {env == other : G.Env}, rest: {run == G.eval(C.tree(),other,S.Exact{}) : S.Value}) ->
  {run == G.eval(C.tree(),env,S.Exact{}) : S.Value}:
  %Equal.sym(G.Env,env,other,same) : {run == G.eval(C.tree(),_,S.Exact{}) : S.Value}
    rest

def inner(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: S.Value, +b: S.Value) ->
  {outer(receiver(rows,xs,ys),a,b,loop(rows,receiver(rows,xs,ys),a,b)) == G.eval(C.tree(),plain(receiver(rows,xs,ys),a,b),S.Exact{}) : S.Value}:
  swapped(loop(rows,receiver(rows,xs,ys),a,b),G.execute(rounds(rows),scope(receiver(rows,xs,ys),a,b),S.Exact{}),receiver(rows,xs,ys),a,b,
    G.eval(C.tree(),plain(receiver(rows,xs,ys),a,b),S.Exact{}),looped(rows,receiver(rows,xs,ys),a,b),
      joined(outer(receiver(rows,xs,ys),a,b,G.execute(rounds(rows),scope(receiver(rows,xs,ys),a,b),S.Exact{})),
        G.execute(P.plant(C.tree(),rounds(rows)),plain(receiver(rows,xs,ys),a,b),S.Exact{}),G.eval(C.tree(),plain(receiver(rows,xs,ys),a,b),S.Exact{}),
        reached(rounds(rows),receiver(rows,xs,ys),a,b),evaluated(rows,xs,ys,a,b)))

def arranged(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat) ->
  {C.inputs(rows,xs,ys,p,q) == plain(receiver(rows,xs,ys),S.word64(p),S.word64(q)) : G.Env}:
  {==}

def translation(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat) ->
  {Model.run(rows,xs,ys,p,q) == G.eval(C.tree(),C.inputs(rows,xs,ys,p,q),S.Exact{}) : S.Value}:
  spelled(Model.run(rows,xs,ys,p,q),C.inputs(rows,xs,ys,p,q),plain(receiver(rows,xs,ys),S.word64(p),S.word64(q)),arranged(rows,xs,ys,p,q),
    joined(Model.run(rows,xs,ys,p,q),outer(receiver(rows,xs,ys),S.word64(p),S.word64(q),loop(rows,receiver(rows,xs,ys),S.word64(p),S.word64(q))),
      G.eval(C.tree(),plain(receiver(rows,xs,ys),S.word64(p),S.word64(q)),S.Exact{}),
      modelled_loop(rows,xs,ys,p,q),inner(rows,xs,ys,S.word64(p),S.word64(q))))
