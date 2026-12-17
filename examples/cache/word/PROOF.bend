import Base
import ./Bits.bend as B
import ./CacheSource.bend as A
import ./CacheProgram.bend as P
import ./LAWS.bend as L
import ./CacheRound.bend as C
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as Q
import ./Model.bend as Model
import ./CacheSteps.bend as U

def start(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,+env: G.Env,+p: S.Policy,+rest: G.Expr) ->
  {G.execute(P.before(5n,P.body(Q.body1()),rest),G.Bind{3n,A.state(a,b,c,d,e),env},p) ==
   G.execute(rest,P.middle(3n,a,b,c,d,e,G.Bind{3n,A.state(a,b,c,d,e),env}),p) : S.Value}:
  {==}

def stop(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,env: G.Env,p: S.Policy) ->
  {G.execute(P.after(5n,P.body(Q.body1())),P.middle(3n,a,b,c,d,e,env),p) ==
    S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  {==}

def suffix() -> G.Expr:
  P.after(5n,P.body(Q.body1()))

def check(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,+env: G.Env,+p: S.Policy) ->
  {G.execute(P.before(5n,P.body(Q.body1()),suffix()),G.Bind{3n,A.state(a,b,c,d,e),env},p) ==
   S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  +input : G.Env = G.Bind{3n,A.state(a,b,c,d,e),env}
  Equal.trans(S.Value,G.execute(P.before(5n,P.body(Q.body1()),suffix()),input,p),
    G.execute(suffix(),P.middle(3n,a,b,c,d,e,input),p),S.Good{C.state(C.round(a,b,c,d),e)},
    start(a,b,c,d,e,env,p,suffix()),stop(a,b,c,d,e,input,p))


def changed(a: Nat,b: Nat,c: Nat,d: Nat,k: Nat,v: Nat) -> S.Value:
  A.state(a,b,c,B.exclusive(64n,d,v),U.words(k))

def scope(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,env: G.Env) -> G.Env:
  G.Bind{0n,changed(a,b,c,d,k,v),G.Bind{2n,S.word(v),
    G.Bind{1n,S.word(v),G.Bind{0n,A.state(a,b,c,d,U.words(k)),env}}}}

def conclude(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+env: G.Env,+p: S.Policy,+code: G.Expr,
  ok: {G.execute(code,G.Bind{3n,A.state(a,b,c,B.exclusive(64n,d,v),U.words(k)),scope(a,b,c,d,k,v,env)},p) ==
    S.Good{C.state(C.round(a,b,c,B.exclusive(64n,d,v)),U.words(k))} : S.Value}) ->
  {G.execute(P.word(0n,1n,2n,3n,1n,code),G.Bind{1n,S.word(v),G.Bind{0n,A.state(a,b,c,d,U.words(k)),env}},p) ==
    S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  +input : G.Env = G.Bind{3n,A.state(a,b,c,B.exclusive(64n,d,v),U.words(k)),scope(a,b,c,d,k,v,env)}
  U.post(G.execute(code,input,p),a,b,c,B.exclusive(64n,d,v),k,v,p,ok)

def run_round(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,+env: G.Env,+p: S.Policy) ->
  {G.execute(Q.body1(),G.Bind{3n,A.state(a,b,c,d,e),env},p) ==
    S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  P.executed(Q.body1(),G.Bind{3n,A.state(a,b,c,d,e),env},p,P.before(5n,P.body(Q.body1()),suffix()),
      S.Good{C.state(C.round(a,b,c,d),e)},{==},check(a,b,c,d,e,env,p))

def call(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+env: G.Env,+p: S.Policy) ->
  {G.execute(P.word(0n,1n,2n,3n,1n,Q.body1()),G.Bind{1n,S.word(v),G.Bind{0n,A.state(a,b,c,d,U.words(k)),env}},p) ==
    S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  conclude(a,b,c,d,k,v,env,p,Q.body1(),
    run_round(a,b,c,B.exclusive(64n,d,v),U.words(k),scope(a,b,c,d,k,v,env),p))

def invoke(+code: G.Expr,+env: G.Env,+p: S.Policy,+split: G.Expr,+before: G.Env,+v: S.Value,
          quote: {split == G.prepare(code,env) : G.Expr},
          given: {before == env : G.Env}, proof: {G.execute(split,before,p) == v : S.Value}) ->
  {G.eval(code,env,p) == v : S.Value}:
  %quote : {G.execute(_,env,p) == v : S.Value}
  %given : {G.execute(split,_,p) == v : S.Value}
  proof

def source(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+p: S.Policy) ->
  {G.eval(Q.tree(),Q.inputs(a,b,c,d,k,v),p) == S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  invoke(Q.tree(),Q.inputs(a,b,c,d,k,v),p,P.word(0n,1n,2n,3n,1n,Q.body1()),
    G.Bind{1n,S.word(v),G.Bind{0n,A.state(a,b,c,d,U.words(k)),G.EmptyEnv{}}},
    S.Good{C.absorb(a,b,c,d,k,v)},{==},{==},call(a,b,c,d,k,v,G.EmptyEnv{},p))

def L.absorb(a,b,c,d,count,v):
  U.word(a,b,c,d,count,v)

def translation(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat) ->
  {Model.run(a,b,c,d,k,v) == G.eval(Q.tree(),Q.inputs(a,b,c,d,k,v),S.Exact{}) : S.Value}:
  +out : S.Value = S.Good{C.absorb(a,b,c,d,k,v)}
  +code = G.eval(Q.tree(),Q.inputs(a,b,c,d,k,v),S.Exact{})
  Equal.trans(S.Value,Model.run(a,b,c,d,k,v),out,code,L.absorb(a,b,c,d,k,v),
    Equal.sym(S.Value,code,out,source(a,b,c,d,k,v,S.Exact{})))

def Safety.total(a,b,c,d,count,v):
  (C.absorb(a,b,c,d,count,v),L.absorb(a,b,c,d,count,v))
