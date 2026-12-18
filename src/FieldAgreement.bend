import Base
import ./BINDINGS.bend as N
import ./Semantics.bend as S
import ./Goose.bend as G

# Child invocations must agree under every caller environment. In
# particular the recursive Let slots shadow the parent only during
# the call. The returned receiver becomes the next iteration's input.
def answer(+child: G.Expr,+r: S.Value,+key: S.Value,env: G.Env) -> S.Value:
  S.seq(r,S.seq(key,G.execute(child,G.Bind{N.size_id(),key,G.Bind{N.size_owner(),r,env}},S.Exact{})))

def Query() -> Type:
  @+r: S.Value -> @+key: S.Value -> @+env: G.Env -> S.Value

def model(+sub: S.Schedule) -> Query():
  +r => +key => +env => N.query(sub,r,key,S.Fault{})

def source(+code: G.Expr) -> Query():
  +r => +key => +env => answer(code,r,key,env)

def Call(+child: S.Schedule,+code: G.Expr) -> Data:
  {model(child) == source(code) : Query()}

def use(+sub: S.Schedule,+child: G.Expr,ih: Call(sub,child),+r: S.Value,+key: S.Value,+env: G.Env) ->
  {N.query(sub,r,key,S.Fault{}) == answer(child,r,key,env) : S.Value}:
  %ih : {model(sub)(r,key,env) == _(r,key,env) : S.Value}
  {==}

def step(+child: G.Expr, +n: Nat) -> G.Expr:
  G.plug(N.step(),n,child)

def loop(n: Nat,links: Nat,child: G.Expr) -> G.Expr:
  G.fold(n,N.size_owner(),N.size_cursor(),N.size_class(),N.size_row(),N.gate(),step(child,links))

def advance(+t: S.Value,env: G.Env) -> G.Env:
  G.Bind{N.size_owner(),S.second(S.first(t)),G.Bind{N.size_class(),S.first(S.first(t)),
    G.Bind{N.size_cursor(),S.second(t),G.Bind{N.size_row(),t,env}}}}

def Paths() -> Type:
  @+env: G.Env -> S.Value

def lower(+plan: S.Schedule) -> Paths():
  +e => N.query(plan,G.lookup(e,N.size_owner()),G.lookup(e,N.size_cursor()),G.lookup(e,N.size_class()))

def upper(+code: G.Expr) -> Paths():
  +e => G.execute(code,e,S.Exact{})

# Compare one iteration with the two unknown continuations kept
# separate. One descends the type graph and one follows the next link.
def turn(enter: Query(), next: Paths()) -> Paths():
  +env =>
    +r = G.lookup(env,N.size_owner())
    +i = G.lookup(env,N.size_cursor())
    +a = G.lookup(env,N.size_class())
    +row = N.read(r,i,a)
    +key = N.key(r,i,a,row)
    +t = N.adjust(r,i,a,enter(r,key,G.Bind{N.size_row(),row,env}))
    S.choose(N.test(r,i,a),
      S.seq(t,S.seq(S.second(t),S.seq(S.first(S.first(t)),
        S.seq(S.second(S.first(t)),next(advance(t,env)))))),
      S.apply(~S.pair,a,r))

def go(+sub: S.Schedule,+prior: S.Schedule) ->
  {lower(S.Visit{sub,prior}) == turn(model(sub),lower(prior)) : Paths()}:
  {==}

def forward(+links: Nat,+child: G.Expr,+n: Nat) ->
  {upper(loop(1n+n,links,child)) == turn(source(child),upper(loop(n,links,child))) : Paths()}:
  {==}

def walk(n: Nat,+links: Nat,+sub: S.Schedule,+child: G.Expr,+ih: Call(sub,child)) ->
  {lower(S.passes(n,sub)) == upper(loop(n,links,child)) : Paths()}:
  match n:
    case 0n:
      {==}
    case 1n+n:
      +n = n
      %Equal.sym(Paths(),upper(loop(1n+n,links,child)),turn(source(child),upper(loop(n,links,child))),
        forward(links,child,n)) :
        {lower(S.passes(1n+n,sub)) == _ : Paths()}
      %ih : {lower(S.passes(1n+n,sub)) == turn(_,upper(loop(n,links,child))) : Paths()}
      %walk(n,links,sub,child,ih) : {lower(S.passes(1n+n,sub)) == turn(model(sub),_) : Paths()}
      go(sub,S.passes(n,sub))
