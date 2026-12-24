import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./LocationCases.bend as X
import ./LocationEntry.bend as E
import ./LocationSource.bend as Src
import ./LocationText.bend as T
import ./LocationTree.bend as Tr
import ./Model.bend as Model
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

# A step only needs to agree on successful values.
def chains(x: S.Value,-f: @+v:S.Value -> S.Value,-g: @+v:S.Value -> S.Value,same: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value}) ->
  {S.chain(x,f) == S.chain(x,g) : S.Value}:
  match x:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def follows(x: S.Value,-f: @+v:S.Value -> S.Value) -> {S.chain(x,f) == S.seq(x,f(x)) : S.Value}:
  match x:
    case S.Fault{}: {==}
    case S.Good{+a}: {==}


# The model's loop is the captured loop, from any environment that holds
# the record, the cursor, the limit and the counters.
def looped(n: Nat,+env: G.Env,+v0: S.Value,+v1: S.Value,+v2: S.Value,+v3: S.Value,+v4: S.Value,+v5: S.Value,+v6: S.Value,+v7: S.Value,
           +i: S.Value,+e: S.Value,+x: S.Value,
           +h0: Src.Reads(env,0n,v0),+hi: Src.Reads(env,7n,i),+he: Src.Reads(env,8n,e),+hx: Src.Reads(env,9n,x)) ->
  {Model.repeat0(n,v0,v1,v2,v3,v4,v5,v6,v7,i,e,x) == G.execute(Src.loop(n),env,S.Exact{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +o : S.Policy = S.Exact{}
      +run = Model.repeat0(1n+k,v0,v1,v2,v3,v4,v5,v6,v7,i,e,x)
      %Equal.sym(S.Value,G.execute(Src.loop(1n+k),env,o),
        Src.turn(k,o,env,S.member(G.lookup(env,0n),0n),G.lookup(env,7n),G.lookup(env,8n),G.lookup(env,9n)),Src.values(k,env,o)) : {run == _ : S.Value}
      %Equal.sym(S.Value,G.lookup(env,0n),v0,h0) : {run == Src.turn(k,o,env,S.member(_,0n),G.lookup(env,7n),G.lookup(env,8n),G.lookup(env,9n)) : S.Value}
      %Equal.sym(S.Value,G.lookup(env,7n),i,hi) : {run == Src.turn(k,o,env,S.member(v0,0n),_,G.lookup(env,8n),G.lookup(env,9n)) : S.Value}
      %Equal.sym(S.Value,G.lookup(env,8n),e,he) : {run == Src.turn(k,o,env,S.member(v0,0n),i,_,G.lookup(env,9n)) : S.Value}
      %Equal.sym(S.Value,G.lookup(env,9n),x,hx) : {run == Src.turn(k,o,env,S.member(v0,0n),i,e,_) : S.Value}
      +go = Src.visited(o,S.member(v0,0n),i,x)
      +j = Src.plus(o,i)
      %chains(go,+v => S.seq(j,Model.repeat0(k,v0,v1,v2,v3,v4,v5,v6,v7,j,e,v)),+v => S.seq(j,G.execute(Src.loop(k),G.Bind{7n,j,G.Bind{9n,v,env}},o)),
        +a => %looped(k,G.Bind{7n,j,G.Bind{9n,S.Good{a},env}},v0,v1,v2,v3,v4,v5,v6,v7,j,e,S.Good{a},h0,{==},he,{==}) :
          {S.seq(j,Model.repeat0(k,v0,v1,v2,v3,v4,v5,v6,v7,j,e,S.Good{a})) == S.seq(j,_) : S.Value}
          {==}) : {run == S.choose(S.binary_with(S.SignedLt{},o,i,e),_,x) : S.Value}
      {==}

# The captured body with one name for the loop and everything after it.
def cut(t: G.Expr) -> G.Expr:
  match t:
    case G.Let{s,G.Passes{a,b,c,d,e,f,g},y}: G.Name{10n}
    case G.Let{s,x,y}: G.Let{s,x,cut(y)}
    case G.If{x,y,z}: G.If{x,cut(y),cut(z)}
    case G.Return{x}: G.Return{cut(x)}
    case G.Block{x}: G.Block{cut(x)}
    case other: other

def token(+p: X.Program,+t: Nat) -> S.Value: S.apply(~S.index,S.table(X.tokens(p)),S.word(t))
def file(+p: X.Program,+t: Nat) -> S.Value: S.apply(~S.index,S.table(X.sources(p)),S.widen_unsigned(S.member(token(p,t),6n)))
def path(+p: X.Program,+t: Nat,+xs: List<&2,Nat>) -> S.Value:
  S.apply(~S.splice,S.buffer(xs),S.part(S.apply(~S.subview,S.view(X.bytes(p)),S.apply(~S.pair,S.member(file(p,t),0n),
    S.calculate(S.Plus{},False{},S.Exact{},S.member(file(p,t),0n),S.member(file(p,t),1n))))))
def first(+p: X.Program,+t: Nat) -> S.Value: S.member(file(p,t),2n)
def limit(+p: X.Program,+t: Nat) -> S.Value: S.widen32(S.member(token(p,t),1n))

def before(+p: X.Program,+t: Nat,+xs: List<&2,Nat>) -> G.Env:
  G.Bind{9n,Src.pair(1n,1n),G.Bind{8n,limit(p,t),G.Bind{7n,first(p,t),G.Bind{6n,S.word(1n),G.Bind{5n,S.word(1n),G.Bind{2n,path(p,t,xs),
    G.Bind{4n,file(p,t),G.Bind{3n,token(p,t),Tr.env(p,t,xs)}}}}}}}}

# The function around the value of that name.
def around(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+v: S.Value) -> S.Value:
  G.execute(cut(C.tree()),G.Bind{2n,S.buffer(xs),G.Bind{1n,S.word(t),G.Bind{0n,Tr.record(p),G.Bind{10n,v,G.EmptyEnv{}}}}},S.Exact{})

def repeat(+p: X.Program,+t: Nat,+xs: List<&2,Nat>) -> S.Value:
  Model.repeat0(1n+S.count(X.bytes(p)),Tr.record(p),S.word(t),S.buffer(xs),token(p,t),file(p,t),path(p,t,xs),S.word(1n),S.word(1n),
    first(p,t),limit(p,t),Src.pair(1n,1n))

def rest(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+v: S.Value) -> S.Value:
  G.execute(Tr.last(1n+S.count(X.bytes(p))),G.Bind{9n,v,before(p,t,xs)},S.Exact{})

def modeled(+p: X.Program,+t: Nat,+xs: List<&2,Nat>) ->
  {Model.fn18881(Tr.record(p),S.word(t),S.buffer(xs)) == around(p,t,xs,S.chain(repeat(p,t,xs),+v => rest(p,t,xs,v))) : S.Value}: {==}

def captured(+p: X.Program,+t: Nat,+xs: List<&2,Nat>) ->
  {G.execute(Tr.tree(1n+S.count(X.bytes(p))),Tr.env(p,t,xs),S.Exact{}) ==
   around(p,t,xs,Tr.finish(S.count(X.bytes(p)),before(p,t,xs),S.Exact{},G.execute(Src.loop(1n+S.count(X.bytes(p))),before(p,t,xs),S.Exact{}))) : S.Value}: {==}

def translated(+p: X.Program,+t: Nat,+xs: List<&2,Nat>) ->
  {Model.fn18881(Tr.record(p),S.word(t),S.buffer(xs)) == G.eval(C.tree(),Tr.env(p,t,xs),S.Exact{}) : S.Value}:
  +o : S.Policy = S.Exact{}
  +k = S.count(X.bytes(p))
  +run = Model.fn18881(Tr.record(p),S.word(t),S.buffer(xs))
  +loop = G.execute(Src.loop(1n+k),before(p,t,xs),o)
  %Equal.sym(S.Value,G.eval(C.tree(),Tr.env(p,t,xs),o),G.execute(Tr.tree(1n+k),Tr.env(p,t,xs),o),Tr.prepares(p,t,xs,o)) : {run == _ : S.Value}
  %Equal.sym(S.Value,G.execute(Tr.tree(1n+k),Tr.env(p,t,xs),o),around(p,t,xs,Tr.finish(k,before(p,t,xs),o,loop)),captured(p,t,xs)) : {run == _ : S.Value}
  %looped(1n+k,before(p,t,xs),Tr.record(p),S.word(t),S.buffer(xs),token(p,t),file(p,t),path(p,t,xs),S.word(1n),S.word(1n),
    first(p,t),limit(p,t),Src.pair(1n,1n),{==},{==},{==},{==}) : {run == around(p,t,xs,Tr.finish(k,before(p,t,xs),o,_)) : S.Value}
  %follows(repeat(p,t,xs),+v => rest(p,t,xs,v)) : {run == around(p,t,xs,_) : S.Value}
  modeled(p,t,xs)

# The addresses play no part in the source.
def program(+p0: List<&2,Nat>,+p1: List<&2,List<&2,Nat>>,+p2: List<&2,List<&2,Nat>>) -> X.Program:
  X.Holding{p0,p1,p2,0n,0n,0n,0n,0n,0n,0n}

def translation(+p0: List<&2,Nat>,+p1: List<&2,List<&2,Nat>>,+p2: List<&2,List<&2,Nat>>,+p3: Nat,+p4: List<&2,Nat>) ->
  {Model.run(p0,p1,p2,p3,p4) == G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4),S.Exact{}) : S.Value}:
  translated(program(p0,p1,p2),S.bits64(p3),p4)

def Laws.described(p0,p1,p2,p3,p4,allowed):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +p4 = p4
  Equal.trans(S.Value,Model.run(p0,p1,p2,p3,p4),G.eval(C.tree(),C.inputs(p0,p1,p2,p3,p4),S.Exact{}),
    S.Good{S.Buffer{p4,T.described(p0,p1,p2,S.bits64(p3))}},translation(p0,p1,p2,p3,p4),
    E.exact(program(p0,p1,p2),S.bits64(p3),p4,allowed))

def Safety.total(p0,p1,p2,p3,p4,allowed):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +p4 = p4
  (S.Buffer{p4,T.described(p0,p1,p2,S.bits64(p3))},Laws.described(p0,p1,p2,p3,p4,allowed))

# Without tokens every token is unknown.
def Safety.satisfiable():
  ([],([],([],(0n,([],{==})))))
