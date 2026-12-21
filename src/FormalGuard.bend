import Base
import ./Capture.bend as C
import ./FormalSource.bend as U
import ./Goose.bend as G
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z

# Quote the checked contract separately from the decoder. Neither the
# stop value nor the guard reads the symbol. Only the step reads next.
def inside(+x: G.Expr,op: S.Op) -> G.Expr:
  G.If{G.Binary{S.SignedGe{},x,G.Integer{0n}},
    G.Binary{op,x,G.Length{G.Member{0n,4n}}},G.Boolean{False{}}}

def j() -> G.Expr:
  G.Second{G.Name{5n}}

def i() -> G.Expr:
  G.First{G.Name{5n}}

def stop() -> G.Expr:
  G.Not{G.Binary{S.Lt{},i(),G.Name{4n}}}

def step() -> G.Expr:
  G.Pair{G.Endpoint{G.Integer{1n},i()},
    G.Widen32{G.Column{G.Member{0n,4n},G.Pair{j(),G.Integer{6n}}}}}

def loop(k: Nat) -> G.Expr:
  G.walk(k,5n,inside(j(),S.Lt{}),stop(),G.Boolean{True{}},step(),G.Boolean{False{}})

def quote(g: List<&2,Nat>) -> G.Expr:
  +q : G.Expr = G.Compute{S.Minus{},False{},G.Integer{0n},G.Magnitude{g}}
  G.If{G.Binary{S.SignedGe{},G.Name{3n},G.Integer{0n}},G.Boolean{True{}},
    G.If{G.Binary{S.SignedLe{},G.Name{3n},q},
      G.Let{4n,G.Compute{S.Minus{},False{},q,G.Name{3n}},
        G.If{inside(G.Name{4n},S.Le{}),
          G.If{inside(G.Name{2n},S.Lt{}),
            G.Let{5n,G.Pair{G.Integer{0n},G.Widen32{G.Column{G.Member{0n,4n},G.Pair{G.Name{2n},G.Integer{4n}}}}},
              G.Walk{0n,4n,5n,inside(j(),S.Lt{}),stop(),G.Boolean{True{}},step(),G.Boolean{False{}}}},
            G.Boolean{False{}}},G.Boolean{False{}}}},
      G.Compute{S.Plus{},True{},G.Name{1n},G.Compute{S.Minus{},False{},G.Boundary{True{},0n},G.Name{3n}}}}}

def captured() -> {Q.entry() == quote([64n,4n,61n]) : G.Expr}:
  {==}

def test(op: S.Op,+x: S.Value,tab: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},x,S.word(0n)),
    S.binary(op,S.Exact{},x,S.length(tab)),S.bit(False{}))

def advance(+state: S.Value,tab: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.endpoint,S.word(1n),S.first(state)),
    S.widen32(S.apply(~S.column,tab,S.apply(~S.pair,S.second(state),S.word(6n)))))

def turn(+tab: S.Value,n: S.Value,+state: S.Value,next: S.Value) -> S.Value:
  S.choose(test(S.Lt{},S.second(state),tab),
    S.choose(S.invert(S.binary(S.Lt{},S.Exact{},S.first(state),n)),S.bit(True{}),
      S.seq(advance(state,tab),next)),S.bit(False{}))

def visits(k: Nat,+tab: S.Value,+n: S.Value,+state: S.Value) -> S.Value:
  match k:
    case 0n: S.Fault{}
    case 1n+r: turn(tab,n,state,visits(r,tab,n,advance(state,tab)))

def walk(k: Nat,+env: G.Env,+state: S.Value) ->
  {G.execute(loop(k),G.Bind{5n,state,env},S.Exact{}) ==
   visits(k,U.rows(env),G.lookup(env,4n),state) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +r:
      %walk(r,G.Bind{5n,state,env},advance(state,U.rows(env))) :
        {G.execute(loop(1n+r),G.Bind{5n,state,env},S.Exact{}) ==
          turn(U.rows(env),G.lookup(env,4n),state,_) : S.Value}
      {==}

def counted(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: S.Value,next: S.Value) -> S.Value:
  S.seq(n,S.choose(test(S.Le{},n,S.table(xs)),
    S.choose(test(S.Lt{},S.word(f),S.table(xs)),S.seq(U.seed(xs,f),next),S.bit(False{})),S.bit(False{})))

def query(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: S.Value) -> S.Value:
  counted(xs,f,n,visits(1n+S.rows(xs),S.table(xs),n,U.seed(xs,f)))

def add(s: Nat,e: Nat) -> S.Value:
  S.calculate(S.Plus{},True{},S.Exact{},S.word(s),
    S.calculate(S.Minus{},False{},S.Exact{},S.boundary(True{},0n),S.word(e)))

def decide(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+q: S.Value,next: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(e,0n))),S.bit(True{}),
    S.choose(S.binary(S.SignedLe{},S.Exact{},S.word(e),q),
      counted(xs,f,S.calculate(S.Minus{},False{},S.Exact{},q,S.word(e)),next),add(s,e)))

def check(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+q: S.Value) -> S.Value:
  decide(xs,s,f,e,q,visits(1n+S.rows(xs),S.table(xs),
    S.calculate(S.Minus{},False{},S.Exact{},q,S.word(e)),U.seed(xs,f)))

def agree(+g: List<&2,Nat>,+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat) ->
  {G.eval(quote(g),U.supplied(xs,s,f,e),S.Exact{}) == check(xs,s,f,e,U.minus(g)) : S.Value}:
  +env : G.Env = G.Bind{4n,U.want(g,e),U.supplied(xs,s,f,e)}
  %walk(1n+S.rows(xs),env,U.seed(xs,f)) :
    {G.eval(quote(g),U.supplied(xs,s,f,e),S.Exact{}) == decide(xs,s,f,e,U.minus(g),_) : S.Value}
  {==}

def verified(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+g: List<&2,Nat>,+q: Nat,
             same: {Q.entry() == quote(g) : G.Expr},value: {U.minus(g) == S.word(q) : S.Value}) ->
  {G.eval(Q.entry(),C.inputs(xs,s,f,e),S.Exact{}) ==
   check(xs,S.bits64(s),S.bits64(f),S.bits64(e),S.word(q)) : S.Value}:
  %Equal.sym(G.Expr,Q.entry(),quote(g),same) :
    {G.eval(_,C.inputs(xs,s,f,e),S.Exact{}) ==
     check(xs,S.bits64(s),S.bits64(f),S.bits64(e),S.word(q)) : S.Value}
  %value : {G.eval(quote(g),C.inputs(xs,s,f,e),S.Exact{}) ==
     check(xs,S.bits64(s),S.bits64(f),S.bits64(e),_) : S.Value}
  agree(g,xs,S.bits64(s),S.bits64(f),S.bits64(e))
