import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./Goose.bend as G
import ./Capture.bend as Q

# Child invocations must agree under every caller environment. In
# particular the recursive Let slots shadow the parent only during
# the call. The returned receiver becomes the next iteration's input.
def answer(+child: G.Expr,+r: S.Value,+key: S.Value,env: G.Env) -> S.Value:
  S.seq(r,S.seq(key,G.execute(child,G.Bind{1n,key,G.Bind{0n,r,env}},S.Exact{})))

def Query() -> Type:
  @+r: S.Value -> @+key: S.Value -> @+env: G.Env -> S.Value

def model(+sub: S.Schedule) -> Query():
  +r => +key => +env => M.query0(sub,r,key,S.Fault{})

def source(+code: G.Expr) -> Query():
  +r => +key => +env => answer(code,r,key,env)

def Call(+child: S.Schedule,+code: G.Expr) -> Data:
  {model(child) == source(code) : Query()}

def use(+sub: S.Schedule,+child: G.Expr,ih: Call(sub,child),+r: S.Value,+key: S.Value,+env: G.Env) ->
  {M.query0(sub,r,key,S.Fault{}) == answer(child,r,key,env) : S.Value}:
  %ih : {model(sub)(r,key,env) == _(r,key,env) : S.Value}
  {==}

def step(+child: G.Expr, +n: Nat) -> G.Expr:
  G.plug(Q.step0(),n,child)

def loop(n: Nat,links: Nat,child: G.Expr) -> G.Expr:
  G.fold(n,0n,8n,7n,9n,Q.gate0(),step(child,links))

def advance(+t: S.Value,env: G.Env) -> G.Env:
  G.Bind{0n,S.second(S.first(t)),G.Bind{7n,S.first(S.first(t)),
    G.Bind{8n,S.second(t),G.Bind{9n,t,env}}}}

def Paths() -> Type:
  @+env: G.Env -> S.Value

def lower(+plan: S.Schedule) -> Paths():
  +e => M.query0(plan,G.lookup(e,0n),G.lookup(e,8n),G.lookup(e,7n))

def upper(+code: G.Expr) -> Paths():
  +e => G.execute(code,e,S.Exact{})

# Compare one iteration with the two unknown continuations kept
# separate. One descends the type graph and one follows the next link.
def turn(enter: Query(), next: Paths()) -> Paths():
  +env =>
    +r = G.lookup(env,0n)
    +i = G.lookup(env,8n)
    +a = G.lookup(env,7n)
    +row = M.read0(r,i,a)
    +key = M.key0(r,i,a,row)
    +t = M.adjust0(r,i,a,enter(r,key,G.Bind{9n,row,env}))
    S.choose(M.test0(r,i,a),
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
