import Base
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Model.bend as M
import ./Capture.bend as C

# All private state is in slot 7, so the outer count and table remain
# independently addressable across any history of earlier pair bindings.
def loop(n: Nat) -> G.Expr:
  G.walk(n,7n,G.Binary{S.SignedLt{},G.First{G.Name{7n}},G.Name{4n}},G.Boolean{False{}},G.Abort{},
    G.Pair{G.Compute{S.Plus{},False{},G.First{G.Name{7n}},G.Integer{1n}},
      G.Widen32{G.Column{G.Member{0n,4n},G.Pair{G.Second{G.Name{7n}},G.Integer{6n}}}}},
    G.Return{G.Widen32{G.Column{G.Member{0n,4n},G.Pair{G.Second{G.Name{7n}},G.Integer{11n}}}}})

def rows(env: G.Env) -> S.Value:
  S.member(G.lookup(env,0n),4n)

def advance(+state: S.Value,tab: S.Value) -> S.Value:
  S.apply(~S.pair,S.calculate(S.Plus{},False{},S.Exact{},S.first(state),S.word(1n)),
    S.widen32(S.apply(~S.column,tab,S.apply(~S.pair,S.second(state),S.word(6n)))))

def choice(+state: S.Value,+env: G.Env,next: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},S.first(state),G.lookup(env,4n)),
    S.seq(advance(state,rows(env)),next),
    S.widen32(S.apply(~S.column,rows(env),S.apply(~S.pair,S.second(state),S.word(11n)))))

def walk(n: Nat,+env: G.Env,+state: S.Value) ->
  {G.execute(loop(n),G.Bind{7n,state,env},S.Exact{}) ==
   M.walk(n,rows(env),G.lookup(env,4n),state) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %walk(k,G.Bind{7n,state,env},advance(state,rows(env))) :
        {G.execute(loop(1n+k),G.Bind{7n,state,env},S.Exact{}) == choice(state,env,_) : S.Value}
      {==}

def quote(+g: List<&2,Nat>) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedGe{}, G.Name{3n}, G.Integer{0n}}, G.Block{G.Return{G.Name{3n}}},
    G.If{G.Binary{S.SignedLe{}, G.Name{3n}, G.Compute{S.Minus{}, False{}, G.Integer{0n}, G.Magnitude{g}}}, G.Block{G.Let{4n, G.Compute{S.Minus{}, False{}, G.Compute{S.Minus{}, False{}, G.Integer{0n}, G.Magnitude{g}}, G.Name{3n}},
    G.Let{7n, G.Pair{G.Integer{0n}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Name{2n}, G.Integer{4n}}}}}, G.Walk{0n, 4n, 7n, G.Binary{S.SignedLt{}, G.First{G.Name{7n}}, G.Name{4n}}, G.Boolean{False{}}, G.Abort{}, G.Pair{G.Compute{S.Plus{}, False{}, G.First{G.Name{7n}}, G.Integer{1n}}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Second{G.Name{7n}}, G.Integer{6n}}}}}, G.Return{G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Second{G.Name{7n}}, G.Integer{11n}}}}}}}}},
    G.Return{G.Compute{S.Plus{}, False{}, G.Name{1n}, G.Compute{S.Minus{}, False{}, G.Boundary{True{}, 0n}, G.Name{3n}}}}}}}

def captured() -> {C.tree() == quote([64n,4n,61n]) : G.Expr}:
  {==}

def minus(g: List<&2,Nat>) -> S.Value:
  S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.magnitude(g))

def want(g: List<&2,Nat>,e: Nat) -> S.Value:
  S.calculate(S.Minus{},False{},S.Exact{},minus(g),S.word(e))

def seed(xs: List<&2,List<&2,Nat>>,f: Nat) -> S.Value:
  S.apply(~S.pair,S.word(0n),S.widen32(S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(f),S.word(4n)))))

def arms(+g: List<&2,Nat>,+xs: List<&2,List<&2,Nat>>,s: Nat,f: Nat,+e: Nat,next: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},S.word(e),S.word(0n)),S.word(e),
    S.choose(S.binary(S.SignedLe{},S.Exact{},S.word(e),minus(g)),
      S.seq(want(g,e),S.seq(seed(xs,f),next)),
      S.calculate(S.Plus{},False{},S.Exact{},S.word(s),
        S.calculate(S.Minus{},False{},S.Exact{},S.boundary(True{},0n),S.word(e)))))

def inputs(xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.blank())

def supplied(xs: List<&2,List<&2,Nat>>,s: Nat,f: Nat,e: Nat) -> G.Env:
  G.Bind{3n,S.word(e),G.Bind{2n,S.word(f),G.Bind{1n,S.word(s),G.Bind{0n,inputs(xs),G.EmptyEnv{}}}}}

def sign(+g: List<&2,Nat>,+a: S.Value,+b: S.Value,+c: S.Value,+d: S.Value,+test: Bool) ->
  {M.guarded(g,a,b,c,d,S.bit(test),d) == S.choose(S.bit(test),d,M.rest(g,a,b,c,d)) : S.Value}:
  match test:
    case True{}: {==}
    case False{}: {==}

def invoked(g: List<&2,Nat>,a: S.Value,b: S.Value,c: S.Value,+d: S.Value) -> S.Value:
  M.guarded(g,a,b,c,d,S.binary(S.SignedGe{},S.Exact{},d,S.word(0n)),d)

def agree(+g: List<&2,Nat>,+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat) ->
  {invoked(g,inputs(xs),S.word(s),S.word(f),S.word(e)) ==
   G.eval(quote(g),supplied(xs,s,f,e),S.Exact{}) : S.Value}:
  +env : G.Env = G.Bind{4n,want(g,e),supplied(xs,s,f,e)}
  +x = inputs(xs)
  +test = Cmp.is_ge(Z.compare(e,0n))
  %Equal.sym(S.Value,M.guarded(g,x,S.word(s),S.word(f),S.word(e),S.bit(test),S.word(e)),
    S.choose(S.bit(test),S.word(e),M.rest(g,x,S.word(s),S.word(f),S.word(e))),
    sign(g,x,S.word(s),S.word(f),S.word(e),test)) :
    {_ == G.eval(quote(g),supplied(xs,s,f,e),S.Exact{}) : S.Value}
  %walk(1n+S.rows(xs),env,seed(xs,f)) :
    {arms(g,xs,s,f,e,_) == G.eval(quote(g),supplied(xs,s,f,e),S.Exact{}) : S.Value}
  {==}

def verified(+g: List<&2,Nat>,+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,
             same: {C.tree() == quote(g) : G.Expr},
             emitted: {M.run(xs,s,f,e) == invoked(g,S.put(4n,S.table(xs),S.blank()),S.word64(s),S.word64(f),S.word64(e)) : S.Value}) ->
  {M.run(xs,s,f,e) == G.eval(C.tree(),C.inputs(xs,s,f,e),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,M.run(xs,s,f,e),invoked(g,S.put(4n,S.table(xs),S.blank()),S.word64(s),S.word64(f),S.word64(e)),emitted) :
    {_ == G.eval(C.tree(),C.inputs(xs,s,f,e),S.Exact{}) : S.Value}
  %Equal.sym(G.Expr,C.tree(),quote(g),same) :
    {invoked(g,S.put(4n,S.table(xs),S.blank()),S.word64(s),S.word64(f),S.word64(e)) == G.eval(_,C.inputs(xs,s,f,e),S.Exact{}) : S.Value}
  agree(g,xs,S.bits64(s),S.bits64(f),S.bits64(e))

def translation(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat) ->
  {M.run(xs,s,f,e) == G.eval(C.tree(),C.inputs(xs,s,f,e),S.Exact{}) : S.Value}:
  verified([64n,4n,61n],xs,s,f,e,captured(),{==})
