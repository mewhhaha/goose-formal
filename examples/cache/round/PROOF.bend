import Base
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
  {G.execute(P.before(5n,P.body(Q.tree()),rest),G.Bind{0n,A.state(a,b,c,d,e),env},p) ==
   G.execute(rest,P.middle(0n,a,b,c,d,e,G.Bind{0n,A.state(a,b,c,d,e),env}),p) : S.Value}:
  {==}

def stop(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,env: G.Env,p: S.Policy) ->
  {G.execute(P.after(5n,P.body(Q.tree())),P.middle(0n,a,b,c,d,e,env),p) ==
    S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  {==}

def suffix() -> G.Expr:
  P.after(5n,P.body(Q.tree()))

def check(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,+env: G.Env,+p: S.Policy) ->
  {G.execute(P.before(5n,P.body(Q.tree()),suffix()),G.Bind{0n,A.state(a,b,c,d,e),env},p) ==
   S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  +input : G.Env = G.Bind{0n,A.state(a,b,c,d,e),env}
  Equal.trans(S.Value,G.execute(P.before(5n,P.body(Q.tree()),suffix()),input,p),
    G.execute(suffix(),P.middle(0n,a,b,c,d,e,input),p),S.Good{C.state(C.round(a,b,c,d),e)},
    start(a,b,c,d,e,env,p,suffix()),stop(a,b,c,d,e,input,p))

def source(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+p: S.Policy) ->
  {G.eval(Q.tree(),Q.inputs(a,b,c,d),p) == S.Good{C.state(C.round(a,b,c,d),S.EmptyRecord{})} : S.Value}:
  P.apply(Q.tree(),Q.inputs(a,b,c,d),p,P.before(5n,P.body(Q.tree()),suffix()),
    G.Bind{0n,A.state(a,b,c,d,S.EmptyRecord{}),G.EmptyEnv{}},
    S.Good{C.state(C.round(a,b,c,d),S.EmptyRecord{})},{==},{==},
    check(a,b,c,d,S.EmptyRecord{},G.EmptyEnv{},p))

def L.lanes(a,b,c,d):
  U.stages(a,b,c,d,S.EmptyRecord{})

def translation(+a: Nat,+b: Nat,+c: Nat,+d: Nat) ->
  {Model.run(a,b,c,d) == G.eval(Q.tree(),Q.inputs(a,b,c,d),S.Exact{}) : S.Value}:
  +out : S.Value = S.Good{C.state(C.round(a,b,c,d),S.EmptyRecord{})}
  +code = G.eval(Q.tree(),Q.inputs(a,b,c,d),S.Exact{})
  Equal.trans(S.Value,Model.run(a,b,c,d),out,code,L.lanes(a,b,c,d),
    Equal.sym(S.Value,code,out,source(a,b,c,d,S.Exact{})))

def Safety.total(a,b,c,d):
  (C.state(C.round(a,b,c,d),S.EmptyRecord{}),L.lanes(a,b,c,d))
