import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./NestModel.bend as N
import ./HeapModel.bend as T

# The quoted tree is one call. Take it apart rather than repeat it.
def inside(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{x}: inside(x)
    case G.Deep{r,l,n,x}: x
    case other: other

def body() -> G.Expr:
  inside(C.tree())

type Parts is Data:
  Loop{test: G.Expr, stop: G.Expr, found: G.Expr, step: G.Expr, finish: G.Expr}
  Straight{}

def loop(e: G.Expr) -> Parts:
  match e:
    case G.If{t,x,y}: loop(y)
    case G.Let{s,x,y}: loop(y)
    case G.Walk{r,f,c,test,stop,found,step,finish}: Loop{test,stop,found,step,finish}
    case _: Straight{}

# The statements before the walk hold recursive calls of their own.
def around(e: G.Expr, +child: G.Expr, w: G.Expr) -> G.Expr:
  match e:
    case G.If{t,x,y}: G.If{G.plug(t,0n,child),x,around(y,child,w)}
    case G.Let{s,x,y}: G.Let{s,x,around(y,child,w)}
    case G.Walk{_,_,_,_,_,_,_,_}: w
    case other: other

def round(p: Parts, +child: G.Expr, next: G.Expr) -> G.Expr:
  match p:
    case Loop{test,stop,found,step,finish}: G.If{test,G.If{G.plug(stop,0n,child),found,G.Let{6n,step,next}},finish}
    case Straight{}: G.Abort{}

def code(plan: S.Schedule) -> G.Expr:
  match plan:
    case S.Query{S.Visit{sub,rest}}: G.Block{around(body(),code(sub),code(rest))}
    case S.Visit{sub,rest}: round(loop(body()),code(sub),code(rest))
    case _: G.Abort{}

def walk(+child: G.Expr, n: Nat) -> G.Expr:
  match n:
    case 0n: G.Abort{}
    case 1n+k: round(loop(body()),child,walk(child,k))

def visits(n: Nat, +plan: S.Schedule, +child: G.Expr, +ok: {code(plan) == child : G.Expr}) ->
  {code(S.passes(n,plan)) == walk(child,n) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %ok : {round(loop(body()),code(plan),code(S.passes(k,plan))) == round(loop(body()),_,walk(child,k)) : G.Expr}
      %visits(k,plan,child,ok) : {round(loop(body()),code(plan),code(S.passes(k,plan))) == round(loop(body()),code(plan),_) : G.Expr}
      {==}

def unrolled(p: Parts, n: Nat, +links: Nat, +child: G.Expr) -> G.Expr:
  match p:
    case Loop{test,stop,found,step,finish}: G.walk(n,6n,test,G.plug(stop,links,child),found,step,finish)
    case Straight{}: G.Abort{}

def rolled(n: Nat, +links: Nat, +child: G.Expr) ->
  {unrolled(loop(body()),n,links,child) == walk(child,n) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %rolled(k,links,child) :
        {unrolled(loop(body()),1n+k,links,child) == round(loop(body()),child,_) : G.Expr}
      {==}

def tree(n: Nat, +links: Nat) -> G.Expr:
  G.descend(n,links,body())

def opening(+child: G.Expr, w: G.Expr) -> G.Expr:
  G.Block{around(body(),child,w)}

def schedule(n: Nat, +links: Nat) -> {code(S.schedule(n,1n+links)) == tree(n,links) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +sub = S.schedule(k,1n+links)
      +child = tree(k,links)
      +ok = schedule(k,links)
      %Equal.sym(G.Expr,unrolled(loop(body()),links,links,child),walk(child,links),rolled(links,links,child)) : {code(S.schedule(1n+k,1n+links)) == opening(child,_) : G.Expr}
      %visits(links,sub,child,ok) : {code(S.schedule(1n+k,1n+links)) == opening(child,_) : G.Expr}
      %ok : {code(S.schedule(1n+k,1n+links)) == opening(_,code(S.passes(links,sub))) : G.Expr}
      {==}

# A call reads its four arguments first, so a fault there wins.
def entered(+plan: S.Schedule, +env: G.Env, +p: S.Policy) -> S.Value:
  S.seq(G.lookup(env,0n),S.seq(G.lookup(env,1n),S.seq(G.lookup(env,2n),S.seq(G.lookup(env,3n),
    G.execute(code(plan),env,p)))))

def run(+plan: S.Schedule, +p: S.Policy, +env: G.Env) -> S.Value:
  T.search(plan,p,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),G.lookup(env,3n),G.lookup(env,4n),G.lookup(env,5n),G.lookup(env,6n))

# The call leaves the caller's row and cursor in scope. The model drops them.
def called(+plan: S.Schedule, +p: S.Policy, +env: G.Env) -> S.Value:
  T.search(plan,p,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),G.lookup(env,3n),S.Fault{},S.Fault{},S.Fault{})

def row(+env: G.Env) -> S.Value:
  S.apply(~S.index,S.member(G.lookup(env,0n),4n),G.lookup(env,1n))

# The scope of the calls on the operands.
def fetched(+env: G.Env) -> G.Env:
  G.Bind{5n,S.member(row(env),2n),G.Bind{4n,row(env),env}}

def opened(+env: G.Env) -> G.Env:
  G.Bind{6n,S.member(row(env),4n),fetched(env)}

def link(+env: G.Env) -> S.Value:
  S.apply(~S.column,S.member(G.lookup(env,0n),4n),S.apply(~S.pair,S.widen32(G.lookup(env,6n)),S.word(6n)))

def moved(+env: G.Env) -> G.Env:
  G.Bind{6n,link(env),env}

def bound(+v: S.Value, +env: G.Env, +p: S.Policy) -> G.Env:
  +v3 = G.lookup(env,3n)
  +v2 = G.lookup(env,2n)
  +v0 = G.lookup(env,0n)
  G.Bind{3n,S.calculate(S.Plus{},False{},p,v3,S.word(1n)),G.Bind{2n,v2,G.Bind{1n,v,G.Bind{0n,v0,env}}}}

def side(+env: G.Env, +p: S.Policy) -> G.Env:
  bound(S.widen32(G.lookup(env,6n)),env,p)

def child(+env: G.Env, +p: S.Policy, k: Nat) -> G.Env:
  bound(S.widen32(S.member(row(env),k)),fetched(env),p)

# One visit, over the answers of its call and of the next visit.
def visit(+env: G.Env, s: S.Value, next: S.Value) -> S.Value:
  S.choose(T.linked(G.lookup(env,6n)),S.choose(s,S.bit(True{}),S.seq(link(env),next)),S.bit(False{}))

def one(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env, p: S.Policy) ->
  {G.execute(code(S.Visit{sub,rest}),env,p) == visit(env,entered(sub,side(env,p),p),G.execute(code(rest),moved(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def step_is(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env, +p: S.Policy) ->
  {run(S.Visit{sub,rest},p,env) == visit(env,called(sub,p,side(env,p)),run(rest,p,moved(env))) : S.Value}:
  {==}

def nothing(+a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value) ->
  {S.seq(a,S.seq(b,S.seq(c,S.seq(d,S.Fault{})))) == S.Fault{} : S.Value}:
  match a b c d:
    case S.Fault{} _ _ _: {==}
    case S.Good{_} S.Fault{} _ _: {==}
    case S.Good{_} S.Good{_} S.Fault{} _: {==}
    case S.Good{_} S.Good{_} S.Good{_} S.Fault{}: {==}
    case S.Good{_} S.Good{_} S.Good{_} S.Good{_}: {==}

def none(+env: G.Env, +p: S.Policy) -> {entered(S.NoChild{},env,p) == called(S.NoChild{},p,env) : S.Value}:
  nothing(G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),G.lookup(env,3n))

# A call up to its walk, over the answers of the calls on its operands.
def first(+env: G.Env, a: S.Value, b: S.Value, c: S.Value, next: S.Value) -> S.Value:
  +v4 = row(env)
  +v5 = S.member(v4,2n)
  S.seq(G.lookup(env,0n),S.seq(G.lookup(env,1n),S.seq(G.lookup(env,2n),S.seq(G.lookup(env,3n),
    S.choose(N.either(S.binary(S.SignedLt{},S.Exact{},G.lookup(env,1n),S.word(0n)),S.binary(S.SignedGt{},S.Exact{},G.lookup(env,3n),S.word(24n))),S.bit(True{}),
      S.seq(v4,S.seq(v5,S.choose(T.tagged(v5,17n),S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v4,11n)),G.lookup(env,2n)),
        S.choose(T.plain(v5),S.bit(False{}),
        S.choose(N.both(T.linked(S.member(v4,7n)),a),S.bit(True{}),
        S.choose(N.both(T.linked(S.member(v4,8n)),b),S.bit(True{}),
        S.choose(N.both(T.linked(S.member(v4,9n)),c),S.bit(True{}),
          S.seq(S.member(v4,4n),next)))))))))))))

def query(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env, p: S.Policy) ->
  {entered(S.Query{S.Visit{sub,rest}},env,p) ==
   first(env,entered(sub,child(env,p,7n),p),entered(sub,child(env,p,8n),p),entered(sub,child(env,p,9n),p),G.execute(code(rest),opened(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def query_is(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env, +p: S.Policy) ->
  {called(S.Query{S.Visit{sub,rest}},p,env) ==
   first(env,called(sub,p,child(env,p,7n)),called(sub,p,child(env,p,8n)),called(sub,p,child(env,p,9n)),run(rest,p,opened(env))) : S.Value}:
  {==}

# One call, once the calls on its operands and its walk are known to agree.
def meets(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env, +p: S.Policy,
          a: {entered(sub,child(env,p,7n),p) == called(sub,p,child(env,p,7n)) : S.Value}, b: {entered(sub,child(env,p,8n),p) == called(sub,p,child(env,p,8n)) : S.Value},
          c: {entered(sub,child(env,p,9n),p) == called(sub,p,child(env,p,9n)) : S.Value}, ok: {G.execute(code(rest),opened(env),p) == run(rest,p,opened(env)) : S.Value}) ->
  {entered(S.Query{S.Visit{sub,rest}},env,p) == called(S.Query{S.Visit{sub,rest}},p,env) : S.Value}:
  +c7 = called(sub,p,child(env,p,7n))
  +c8 = called(sub,p,child(env,p,8n))
  +c9 = called(sub,p,child(env,p,9n))
  +next = run(rest,p,opened(env))
  %Equal.sym(S.Value,called(S.Query{S.Visit{sub,rest}},p,env),first(env,c7,c8,c9,next),query_is(sub,rest,env,p)) : {entered(S.Query{S.Visit{sub,rest}},env,p) == _ : S.Value}
  %a : {entered(S.Query{S.Visit{sub,rest}},env,p) == first(env,_,c8,c9,next) : S.Value}
  %b : {entered(S.Query{S.Visit{sub,rest}},env,p) == first(env,entered(sub,child(env,p,7n),p),_,c9,next) : S.Value}
  %c : {entered(S.Query{S.Visit{sub,rest}},env,p) == first(env,entered(sub,child(env,p,7n),p),entered(sub,child(env,p,8n),p),_,next) : S.Value}
  %ok : {entered(S.Query{S.Visit{sub,rest}},env,p) == first(env,entered(sub,child(env,p,7n),p),entered(sub,child(env,p,8n),p),entered(sub,child(env,p,9n),p),_) : S.Value}
  query(sub,rest,env,p)

# One visit, once its call and the next visit are known to agree.
def turn(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env, +p: S.Policy,
         s: {entered(sub,side(env,p),p) == called(sub,p,side(env,p)) : S.Value},
         ok: {G.execute(code(rest),moved(env),p) == run(rest,p,moved(env)) : S.Value}) ->
  {G.execute(code(S.Visit{sub,rest}),env,p) == run(S.Visit{sub,rest},p,env) : S.Value}:
  +next = run(rest,p,moved(env))
  %s : {G.execute(code(S.Visit{sub,rest}),env,p) == visit(env,_,next) : S.Value}
  %ok : {G.execute(code(S.Visit{sub,rest}),env,p) == visit(env,entered(sub,side(env,p),p),_) : S.Value}
  one(sub,rest,env,p)

# Zero stands for a whole call, and a successor for a walk with that many
# visits left.
def Agrees(k: Nat, n: Nat, links: Nat, +env: G.Env, +p: S.Policy) -> Type:
  match k:
    case 0n:
      +plan = S.schedule(n,1n+links)
      {entered(plan,env,p) == called(plan,p,env) : S.Value}
    case 1n+j:
      +plan = S.passes(j,S.schedule(n,1n+links))
      {G.execute(code(plan),env,p) == run(plan,p,env) : S.Value}

def agrees(n: Nat, k: Nat, +links: Nat, +env: G.Env, +p: S.Policy) -> Agrees(k,n,links,env,p):
  match n k:
    case 0n 0n: none(env,p)
    case _ 1n: {==}
    case 0n 2n+ +j: turn(S.NoChild{},S.passes(j,S.NoChild{}),env,p,none(side(env,p),p),agrees(0n,1n+j,links,moved(env),p))
    case 1n+ +m 0n:
      +sub = S.schedule(m,1n+links)
      meets(sub,S.passes(links,sub),env,p,agrees(m,0n,links,child(env,p,7n),p),agrees(m,0n,links,child(env,p,8n),p),
        agrees(m,0n,links,child(env,p,9n),p),agrees(m,1n+links,links,opened(env),p))
    case 1n+ +m 2n+ +j:
      +low = S.schedule(m,1n+links)
      +sub = S.schedule(1n+m,1n+links)
      +at = side(env,p)
      turn(sub,S.passes(j,sub),env,p,
        meets(low,S.passes(links,low),at,p,agrees(m,0n,links,child(at,p,7n),p),agrees(m,0n,links,child(at,p,8n),p),
          agrees(m,0n,links,child(at,p,9n),p),agrees(m,1n+links,links,opened(at),p)),
        agrees(1n+m,1n+j,links,moved(env),p))

def modeled(+plan: S.Schedule, +env: G.Env) -> S.Value:
  M.nested0(plan,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),G.lookup(env,3n),G.lookup(env,4n),G.lookup(env,5n),G.lookup(env,6n))

def blank(+env: G.Env) -> G.Env:
  G.Bind{6n,S.Fault{},G.Bind{5n,S.Fault{},G.Bind{4n,S.Fault{},env}}}

def model(plan: S.Schedule, +env: G.Env) ->
  {modeled(plan,env) == run(plan,S.Exact{},env) : S.Value}:
  match plan:
    case S.Query{S.Visit{+sub,+rest}}:
      +a = blank(child(env,S.Exact{},7n))
      +b = blank(child(env,S.Exact{},8n))
      +c = blank(child(env,S.Exact{},9n))
      +next = opened(env)
      %model(sub,a) : {modeled(S.Query{S.Visit{sub,rest}},env) == first(env,_,run(sub,S.Exact{},b),run(sub,S.Exact{},c),run(rest,S.Exact{},next)) : S.Value}
      %model(sub,b) : {modeled(S.Query{S.Visit{sub,rest}},env) == first(env,modeled(sub,a),_,run(sub,S.Exact{},c),run(rest,S.Exact{},next)) : S.Value}
      %model(sub,c) : {modeled(S.Query{S.Visit{sub,rest}},env) == first(env,modeled(sub,a),modeled(sub,b),_,run(rest,S.Exact{},next)) : S.Value}
      %model(rest,next) : {modeled(S.Query{S.Visit{sub,rest}},env) == first(env,modeled(sub,a),modeled(sub,b),modeled(sub,c),_) : S.Value}
      {==}
    case S.Visit{+sub,+rest}:
      +s = blank(side(env,S.Exact{}))
      +next = moved(env)
      %model(sub,s) : {modeled(S.Visit{sub,rest},env) == visit(env,_,run(rest,S.Exact{},next)) : S.Value}
      %model(rest,next) : {modeled(S.Visit{sub,rest},env) == visit(env,modeled(sub,s),_) : S.Value}
      {==}
    case S.Query{S.Query{t}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}
