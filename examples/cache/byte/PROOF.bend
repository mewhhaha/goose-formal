import Base
import ./Positive.bend as Plus
import ./Bounds.bend as Bounds
import ./Signed.bend as Z
import ./Residue.bend as R
import ./Complement.bend as D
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
  {G.execute(P.before(5n,P.body(Q.body2()),rest),G.Bind{5n,A.state(a,b,c,d,e),env},p) ==
   G.execute(rest,P.middle(5n,a,b,c,d,e,G.Bind{5n,A.state(a,b,c,d,e),env}),p) : S.Value}:
  {==}

def stop(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,env: G.Env,p: S.Policy) ->
  {G.execute(P.after(5n,P.body(Q.body2())),P.middle(5n,a,b,c,d,e,env),p) ==
    S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  {==}

def suffix() -> G.Expr:
  P.after(5n,P.body(Q.body2()))

def check(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,+env: G.Env,+p: S.Policy) ->
  {G.execute(P.before(5n,P.body(Q.body2()),suffix()),G.Bind{5n,A.state(a,b,c,d,e),env},p) ==
   S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  +input : G.Env = G.Bind{5n,A.state(a,b,c,d,e),env}
  Equal.trans(S.Value,G.execute(P.before(5n,P.body(Q.body2()),suffix()),input,p),
    G.execute(suffix(),P.middle(5n,a,b,c,d,e,input),p),S.Good{C.state(C.round(a,b,c,d),e)},
    start(a,b,c,d,e,env,p,suffix()),stop(a,b,c,d,e,input,p))


def changed(a: Nat,b: Nat,c: Nat,d: Nat,k: Nat,v: Nat) -> S.Value:
  A.state(a,b,c,B.exclusive(64n,d,v),U.words(k))

def scope(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,env: G.Env) -> G.Env:
  G.Bind{2n,changed(a,b,c,d,k,v),G.Bind{4n,S.word(v),
    G.Bind{3n,S.word(v),G.Bind{2n,A.state(a,b,c,d,U.words(k)),env}}}}

def conclude(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+env: G.Env,+p: S.Policy,+code: G.Expr,
  ok: {G.execute(code,G.Bind{5n,A.state(a,b,c,B.exclusive(64n,d,v),U.words(k)),scope(a,b,c,d,k,v,env)},p) ==
    S.Good{C.state(C.round(a,b,c,B.exclusive(64n,d,v)),U.words(k))} : S.Value}) ->
  {G.execute(P.word(2n,3n,4n,5n,2n,code),G.Bind{3n,S.word(v),G.Bind{2n,A.state(a,b,c,d,U.words(k)),env}},p) ==
    S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  +input : G.Env = G.Bind{5n,A.state(a,b,c,B.exclusive(64n,d,v),U.words(k)),scope(a,b,c,d,k,v,env)}
  U.post(G.execute(code,input,p),a,b,c,B.exclusive(64n,d,v),k,v,p,ok)

def run_round(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,+env: G.Env,+p: S.Policy) ->
  {G.execute(Q.body2(),G.Bind{5n,A.state(a,b,c,d,e),env},p) ==
    S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  P.executed(Q.body2(),G.Bind{5n,A.state(a,b,c,d,e),env},p,P.before(5n,P.body(Q.body2()),suffix()),
      S.Good{C.state(C.round(a,b,c,d),e)},{==},check(a,b,c,d,e,env,p))

def call(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+env: G.Env,+p: S.Policy) ->
  {G.execute(P.word(2n,3n,4n,5n,2n,Q.body2()),G.Bind{3n,S.word(v),G.Bind{2n,A.state(a,b,c,d,U.words(k)),env}},p) ==
    S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  conclude(a,b,c,d,k,v,env,p,Q.body2(),
    run_round(a,b,c,B.exclusive(64n,d,v),U.words(k),scope(a,b,c,d,k,v,env),p))

def invoke(+code: G.Expr,+env: G.Env,+p: S.Policy,+split: G.Expr,+before: G.Env,+v: S.Value,
          quote: {split == G.prepare(code,env) : G.Expr},
          given: {before == env : G.Env}, proof: {G.execute(split,before,p) == v : S.Value}) ->
  {G.eval(code,env,p) == v : S.Value}:
  %quote : {G.execute(_,env,p) == v : S.Value}
  %given : {G.execute(split,_,p) == v : S.Value}
  proof

def entry(code: G.Expr) -> G.Expr:
  G.Block{G.Call{1n,G.Let{2n,G.Name{0n},
    G.Let{3n,G.Compute{S.Plus{},False{},G.WidenUnsigned{8n,64n,G.Name{1n}},G.Integer{256n}},
      code}}}}

def input(a: Nat,b: Nat,c: Nat,d: Nat,k: Nat,v: Nat) -> G.Env:
  G.Bind{1n,S.word(v),G.Bind{0n,A.state(a,b,c,d,U.words(k)),G.EmptyEnv{}}}

def marker(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+m: Nat,+code: G.Expr,+out: S.Value,
    ok: {G.execute(code,G.Bind{3n,S.word(S.sum(64n,v,256n)),
        G.Bind{2n,A.state(a,b,c,d,U.words(k)),input(a,b,c,d,k,v)}},S.Modulo{m}) == out : S.Value}) ->
  {G.execute(entry(code),input(a,b,c,d,k,v),S.Modulo{m}) == out : S.Value}:
  ok

def source(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+m: Nat) ->
  {G.eval(Q.tree(),Q.inputs(a,b,c,d,k,v),S.Modulo{m}) ==
    S.Good{C.absorb(a,b,c,d,k,S.sum(64n,v,256n))} : S.Value}:
  invoke(Q.tree(),Q.inputs(a,b,c,d,k,v),S.Modulo{m},entry(P.word(2n,3n,4n,5n,2n,Q.body2())),input(a,b,c,d,k,v),
    S.Good{C.absorb(a,b,c,d,k,S.sum(64n,v,256n))},{==},{==},
    marker(a,b,c,d,k,v,m,P.word(2n,3n,4n,5n,2n,Q.body2()),S.Good{C.absorb(a,b,c,d,k,S.sum(64n,v,256n))},
      call(a,b,c,d,k,S.sum(64n,v,256n),input(a,b,c,d,k,v),S.Modulo{m})))

def forward(fit: Bool,+x: Nat,+env: G.Env,+code: G.Expr,-map: @+v: S.Value -> S.Value,
    empty: {S.Fault{} == map(S.Fault{}) : S.Value},
    good: {G.execute(code,G.Bind{3n,S.word(x),env},S.Exact{}) == map(S.word(x)) : S.Value}) ->
  {S.seq(S.checked(fit,x),G.execute(code,G.Bind{3n,S.checked(fit,x),env},S.Exact{})) ==
    map(S.checked(fit,x)) : S.Value}:
  match fit:
    case False{}: empty
    case True{}: good

def proceed(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+x: Nat,+env: G.Env) ->
  {G.execute(P.word(2n,3n,4n,5n,2n,Q.body2()),G.Bind{3n,S.word(x),
      G.Bind{2n,A.state(a,b,c,d,U.words(k)),env}},S.Exact{}) ==
    Model.callee0(A.state(a,b,c,d,U.words(k)),S.word(x)) : S.Value}:
  +first = G.execute(P.word(2n,3n,4n,5n,2n,Q.body2()),
    G.Bind{3n,S.word(x),G.Bind{2n,A.state(a,b,c,d,U.words(k)),env}},S.Exact{})
  +last = Model.callee0(A.state(a,b,c,d,U.words(k)),S.word(x))
  +out : S.Value = S.Good{C.absorb(a,b,c,d,k,x)}
  Equal.trans(S.Value,first,out,last,call(a,b,c,d,k,x,env,S.Exact{}),
    Equal.sym(S.Value,last,out,U.word(a,b,c,d,k,x)))

def bound(fit: Bool,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+x: Nat,+env: G.Env) ->
  {S.seq(S.checked(fit,x),
    G.execute(P.word(2n,3n,4n,5n,2n,Q.body2()),
      G.Bind{3n,S.checked(fit,x),G.Bind{2n,A.state(a,b,c,d,U.words(k)),env}},S.Exact{})) ==
    Model.callee0(A.state(a,b,c,d,U.words(k)),S.checked(fit,x)) : S.Value}:
  forward(fit,x,G.Bind{2n,A.state(a,b,c,d,U.words(k)),env},P.word(2n,3n,4n,5n,2n,Q.body2()),
    +v => Model.callee0(A.state(a,b,c,d,U.words(k)),v),{==},proceed(a,b,c,d,k,x,env))

def checked(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+code: G.Expr,+out: S.Value,
    ok: {S.seq(S.checked(S.safe(S.Plus{},63n,v,256n),S.sum(64n,v,256n)),
      G.execute(code,G.Bind{3n,S.checked(S.safe(S.Plus{},63n,v,256n),S.sum(64n,v,256n)),
        G.Bind{2n,A.state(a,b,c,d,U.words(k)),input(a,b,c,d,k,v)}},S.Exact{})) == out : S.Value}) ->
  {G.execute(entry(code),input(a,b,c,d,k,v),S.Exact{}) == out : S.Value}:
  ok

def translation(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat) ->
  {Model.run(a,b,c,d,k,v) == G.eval(Q.tree(),Q.inputs(a,b,c,d,k,v),S.Exact{}) : S.Value}:
  +out = Model.callee0(A.state(a,b,c,d,U.words(k)),
    S.checked(S.safe(S.Plus{},63n,v,256n),S.sum(64n,v,256n)))
  +code = G.eval(Q.tree(),Q.inputs(a,b,c,d,k,v),S.Exact{})
  Equal.sym(S.Value,code,out,invoke(Q.tree(),Q.inputs(a,b,c,d,k,v),S.Exact{},entry(P.word(2n,3n,4n,5n,2n,Q.body2())),input(a,b,c,d,k,v),
    out,{==},{==},checked(a,b,c,d,k,v,P.word(2n,3n,4n,5n,2n,Q.body2()),out,
      bound(S.safe(S.Plus{},63n,v,256n),a,b,c,d,k,S.sum(64n,v,256n),input(a,b,c,d,k,v)))))

def fits(+v: Nat,ok: {S.bit(Nat.is_lt(v,256n)) == S.bit(True{}) : S.Value}) ->
  Z.Below(Nat.add(v,256n),Z.weight(63n)):
  proof : Bounds.Truth(Nat.is_lt(v,256n)) =
    %Equal.sym(S.Value,S.bit(Nat.is_lt(v,256n)),S.bit(True{}),ok) : Plus.Assert(_)
    Unit{}
  %Equal.sym(Nat,Nat.add(v,256n),Nat.add(256n,v),Bounds.swap(v,256n)) : Z.Below(_,Z.weight(63n))
  %Equal.sym(Nat,63n,Nat.add(54n,9n),{==}) : Z.Below(Nat.add(256n,v),Z.weight(_))
  Plus.widen(54n,9n,Nat.add(256n,v),Bounds.offset_below(256n,v,256n,R.below(v,256n,proof)))

def L.marker(a,b,c,d,count,v,ok):
  +before = S.put(0n,S.word(a),S.put(1n,S.word(b),S.put(2n,S.word(c),
    S.put(3n,S.word(d),S.put(4n,S.word(count),S.blank())))))
  +x = Nat.add(v,256n)
  %Equal.sym(S.Value,S.calculate(S.Plus{},False{},S.Exact{},S.word(v),S.word(256n)),S.word(x),
    Plus.exact(63n,v,256n,D.twice(x,Z.weight(63n),fits(v,ok)))) :
    {Model.callee0(before,_) == S.Good{C.absorb(a,b,c,d,count,x)} : S.Value}
  U.word(a,b,c,d,count,x)

def Safety.total(a,b,c,d,count,v,ok):
  (C.absorb(a,b,c,d,count,Nat.add(v,256n)),L.marker(a,b,c,d,count,v,ok))

def Safety.satisfiable():
  (0n,0n,0n,0n,0n,1n,{==})
