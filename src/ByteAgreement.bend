import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S

# Pull the five expressions out of the captured loop. Its environment
# keeps the Program, id and global cache policy across every iteration.
def part(t: G.Expr, k: Nat) -> G.Expr:
  match t:
    case G.Block{G.If{a,b,G.Let{i,start,G.If{c,d,G.If{e,f,G.Let{j,init,G.Walk{r,t,s,test,stop,found,step,finish}}}}}}}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _: G.Abort{}

def body(k: Nat) -> G.Expr:
  part(C.tree(),k)

def loop(n: Nat) -> G.Expr:
  G.walk(n,28n,body(0n),body(1n),body(2n),body(3n),body(4n))

def read(env: G.Env, v: S.Value) -> S.Value:
  G.execute(body(3n),G.Bind{28n,v,env},S.Exact{})

def step(+env: G.Env, +v: S.Value, flag: S.Value, next: S.Value) -> S.Value:
  +scope : G.Env = G.Bind{28n,v,G.Bind{25n,flag,env}}
  S.choose(G.execute(body(0n),scope,S.Exact{}),
    S.choose(G.execute(body(1n),scope,S.Exact{}),G.execute(body(2n),scope,S.Exact{}),
      S.seq(read(env,v),next)),G.execute(body(4n),scope,S.Exact{}))

def scan(n: Nat,+env: G.Env, v: S.Value, frozen: Bool) -> S.Value:
  Model.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,12n),v,frozen)

def expand(+k: Nat,+env: G.Env,+v: S.Value,+frozen: Bool) ->
  {scan(1n+k,env,v,frozen) == step(env,v,S.bit(frozen),scan(k,env,read(env,v),frozen)) : S.Value}:
  {==}

def walk(n: Nat,+env: G.Env,+v: S.Value,+frozen: Bool, flag: {G.lookup(env,25n) == S.bit(frozen) : S.Value}) ->
  {G.execute(loop(n),G.Bind{28n,v,env},S.Exact{}) == scan(n,env,v,frozen) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +flag : {G.lookup(env,25n) == S.bit(frozen) : S.Value} = flag
      %Equal.sym(S.Value,scan(1n+k,env,v,frozen),step(env,v,S.bit(frozen),scan(k,env,read(env,v),frozen)),
        expand(k,env,v,frozen)) :
        {G.execute(loop(1n+k),G.Bind{28n,v,env},S.Exact{}) == _ : S.Value}
      %flag :
        {G.execute(loop(1n+k),G.Bind{28n,v,env},S.Exact{}) == step(env,v,_,scan(k,env,read(env,v),frozen)) : S.Value}
      %walk(k,G.Bind{28n,v,env},read(env,v),frozen,flag) :
        {G.execute(loop(1n+k),G.Bind{28n,v,env},S.Exact{}) == step(env,v,G.lookup(env,25n),_) : S.Value}
      {==}

# Split the value of the loop from the surrounding expression. Its
# binders for the memo lookup and initial cursor are still evaluated.
def outer(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{a,b,G.Let{i,start,G.If{c,d,G.If{e,f,G.Let{j,init,loop}}}}}}:
      G.Block{G.If{a,b,G.Let{i,start,G.If{c,d,G.If{e,f,G.Let{j,init,G.Name{33n}}}}}}}
    case _: G.Abort{}

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))

def begin(+ys: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  S.apply(~S.column,S.table(ys),S.apply(~S.pair,S.word(id),S.word(4n)))

def frame(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +f: Bool) -> G.Env:
  known = Model.callee1(input(xs,ys),S.word64(id),S.word(0n),f)
  G.Bind{12n,known,C.inputs(xs,ys,id,f)}

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +f: Bool) ->
  {Model.run(xs,ys,id,f) == G.eval(C.tree(),C.inputs(xs,ys,id,f),S.Exact{}) : S.Value}:
  +env = frame(xs,ys,id,f)
  +v = begin(ys,S.bits64(id))
  +k = S.rows(xs)
  %walk(1n+k,env,v,f,{==}) :
    {G.execute(outer(C.tree()),G.Bind{33n,_,C.inputs(xs,ys,id,f)},S.Exact{}) ==
      G.eval(C.tree(),C.inputs(xs,ys,id,f),S.Exact{}) : S.Value}
  {==}
