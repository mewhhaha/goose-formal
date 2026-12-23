import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./NestSpec.bend as L
import ./BINDINGS.bend as B
import ./NestModel.bend as N

# The quoted tree is one call. Take it apart rather than repeat it.
def body(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{x}: body(x)
    case G.Deep{r,l,n,x}: x
    case other: other

type Parts is Data:
  Loop{test: G.Expr, stop: G.Expr, found: G.Expr, step: G.Expr, finish: G.Expr}
  Straight{}

def loop(e: G.Expr) -> Parts:
  match e:
    case G.If{t,x,y}: loop(y)
    case G.Let{s,x,y}: loop(y)
    case G.Walk{r,f,c,test,stop,found,step,finish}: Loop{test,stop,found,step,finish}
    case _: Straight{}

def around(e: G.Expr, w: G.Expr) -> G.Expr:
  match e:
    case G.If{t,x,y}: G.If{t,x,around(y,w)}
    case G.Let{s,x,y}: G.Let{s,x,around(y,w)}
    case G.Walk{_,_,_,_,_,_,_,_}: w
    case other: other

def round(p: Parts, +child: G.Expr, next: G.Expr) -> G.Expr:
  match p:
    case Loop{test,stop,found,step,finish}:
      G.If{test,G.If{G.plug(stop,0n,child),found,G.Let{B.v5(),step,next}},G.plug(finish,0n,child)}
    case Straight{}: G.Abort{}

def code(plan: S.Schedule) -> G.Expr:
  match plan:
    case S.Query{S.Visit{sub,rest}}: G.Block{around(body(B.tree()),code(rest))}
    case S.Visit{sub,rest}: round(loop(body(B.tree())),code(sub),code(rest))
    case _: G.Abort{}

def test_of(p: Parts) -> G.Expr:
  match p:
    case Loop{test,stop,found,step,finish}: test
    case Straight{}: G.Abort{}

def test() -> G.Expr:
  test_of(loop(body(B.tree())))

def stop_of(p: Parts) -> G.Expr:
  match p:
    case Loop{test,stop,found,step,finish}: stop
    case Straight{}: G.Abort{}

def stop() -> G.Expr:
  stop_of(loop(body(B.tree())))

def found_of(p: Parts) -> G.Expr:
  match p:
    case Loop{test,stop,found,step,finish}: found
    case Straight{}: G.Abort{}

def found() -> G.Expr:
  found_of(loop(body(B.tree())))

def step_of(p: Parts) -> G.Expr:
  match p:
    case Loop{test,stop,found,step,finish}: step
    case Straight{}: G.Abort{}

def step() -> G.Expr:
  step_of(loop(body(B.tree())))

def finish_of(p: Parts) -> G.Expr:
  match p:
    case Loop{test,stop,found,step,finish}: finish
    case Straight{}: G.Abort{}

def finish() -> G.Expr:
  finish_of(loop(body(B.tree())))

def walk(+child: G.Expr, n: Nat) -> G.Expr:
  match n:
    case 0n: G.Abort{}
    case 1n+k: round(loop(body(B.tree())),child,walk(child,k))

def visits(n: Nat, +plan: S.Schedule, +child: G.Expr, +ok: {code(plan) == child : G.Expr}) ->
  {code(S.passes(n,plan)) == walk(child,n) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %ok : {round(loop(body(B.tree())),code(plan),code(S.passes(k,plan))) == round(loop(body(B.tree())),_,walk(child,k)) : G.Expr}
      %visits(k,plan,child,ok) : {round(loop(body(B.tree())),code(plan),code(S.passes(k,plan))) == round(loop(body(B.tree())),code(plan),_) : G.Expr}
      {==}

def rolled(n: Nat, +links: Nat, +child: G.Expr) ->
  {G.walk(n,B.v5(),test(),G.plug(stop(),links,child),found(),step(),G.plug(finish(),links,child)) == walk(child,n) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %rolled(k,links,child) :
        {G.walk(1n+k,B.v5(),test(),G.plug(stop(),links,child),found(),step(),G.plug(finish(),links,child)) ==
         round(loop(body(B.tree())),child,_) : G.Expr}
      {==}

def tree(n: Nat, +links: Nat) -> G.Expr:
  G.descend(n,links,body(B.tree()))

def schedule(n: Nat, +links: Nat) -> {code(S.schedule(n,1n+links)) == tree(n,links) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +sub = S.schedule(k,1n+links)
      +child = tree(k,links)
      %Equal.sym(G.Expr,G.walk(links,B.v5(),test(),G.plug(stop(),links,child),found(),step(),G.plug(finish(),links,child)),walk(child,links),rolled(links,links,child)) : {G.Block{around(body(B.tree()),code(S.passes(links,sub)))} == G.Block{around(body(B.tree()),_)} : G.Expr}
      %visits(links,sub,child,schedule(k,links)) : {G.Block{around(body(B.tree()),code(S.passes(links,sub)))} == G.Block{around(body(B.tree()),_)} : G.Expr}
      {==}

# A call reads its four arguments first, so a fault there wins.
def entered(+plan: S.Schedule, +env: G.Env, +p: S.Policy) -> S.Value:
  S.seq(G.lookup(env,B.v0()),S.seq(G.lookup(env,B.v1()),S.seq(G.lookup(env,B.v2()),S.seq(G.lookup(env,B.v3()),
    G.execute(code(plan),env,p)))))

def run(+plan: S.Schedule, +p: S.Policy, +env: G.Env) -> S.Value:
  N.search(plan,p,G.lookup(env,B.v0()),G.lookup(env,B.v1()),G.lookup(env,B.v2()),G.lookup(env,B.v3()),G.lookup(env,B.v4()),G.lookup(env,B.v5()))

# The call leaves the caller's row and cursor in scope. The model drops them.
def called(+plan: S.Schedule, +p: S.Policy, +env: G.Env) -> S.Value:
  N.search(plan,p,G.lookup(env,B.v0()),G.lookup(env,B.v1()),G.lookup(env,B.v2()),G.lookup(env,B.v3()),S.Fault{},S.Fault{})

def fetched(+env: G.Env) -> G.Env:
  G.Bind{B.v4(),S.apply(~S.index,S.member(G.lookup(env,B.v0()),4n),G.lookup(env,B.v1())),env}

def opened(+env: G.Env) -> G.Env:
  G.Bind{B.v5(),S.member(S.apply(~S.index,S.member(G.lookup(env,B.v0()),4n),G.lookup(env,B.v1())),4n),fetched(env)}

def moved(+env: G.Env) -> G.Env:
  G.Bind{B.v5(),S.apply(~S.column,S.member(G.lookup(env,B.v0()),4n),S.apply(~S.pair,S.widen32(G.lookup(env,B.v5())),S.word(6n))),env}

def bound(+v: S.Value, +env: G.Env, +p: S.Policy) -> G.Env:
  +v3 = G.lookup(env,B.v3())
  +v2 = G.lookup(env,B.v2())
  +v0 = G.lookup(env,B.v0())
  G.Bind{B.v3(),S.calculate(S.Plus{},False{},p,v3,S.word(1n)),G.Bind{B.v2(),v2,G.Bind{B.v1(),v,G.Bind{B.v0(),v0,env}}}}

def side(+env: G.Env, +p: S.Policy) -> G.Env:
  bound(S.widen32(G.lookup(env,B.v5())),env,p)

def child(+env: G.Env, +p: S.Policy, k: Nat) -> G.Env:
  bound(S.widen32(S.member(G.lookup(env,B.v4()),k)),env,p)

# One visit, over the answers of its four calls and of the next visit.
def visit(+env: G.Env, s: S.Value, a: S.Value, b: S.Value, c: S.Value, next: S.Value) -> S.Value:
  +v0 = G.lookup(env,B.v0())
  +v2 = G.lookup(env,B.v2())
  +v4 = G.lookup(env,B.v4())
  +v5 = G.lookup(env,B.v5())
  S.choose(S.binary(S.SignedGe32{},S.Exact{},v5,S.word(0n)),
    S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.widen32(v5),S.word(11n)))),v2),
      S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v4,2n)),S.word(10n))),S.bit(True{}),
    S.choose(s,S.bit(True{}),S.seq(S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.widen32(v5),S.word(6n))),next))),
    S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},a,b),c))

# The source joins its two early answers in one test.
def shown(+env: G.Env, s: S.Value, a: S.Value, b: S.Value, c: S.Value, next: S.Value) -> S.Value:
  +v0 = G.lookup(env,B.v0())
  +v2 = G.lookup(env,B.v2())
  +v4 = G.lookup(env,B.v4())
  +v5 = G.lookup(env,B.v5())
  S.choose(S.binary(S.SignedGe32{},S.Exact{},v5,S.word(0n)),
    S.choose(S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.widen32(v5),S.word(11n)))),v2),
      S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v4,2n)),S.word(10n))),S.bit(True{}),
    s),S.bit(True{}),S.seq(S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.widen32(v5),S.word(6n))),next)),
    S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},a,b),c))

def one(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env, p: S.Policy) ->
  {G.execute(code(S.Visit{sub,rest}),env,p) ==
   shown(env,entered(sub,side(env,p),p),entered(sub,child(env,p,7n),p),entered(sub,child(env,p,8n),p),
     entered(sub,child(env,p,9n),p),G.execute(code(rest),moved(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def either(a: S.Value, +s: S.Value, +x: S.Value) ->
  {S.choose(S.choose(a,S.bit(True{}),s),S.bit(True{}),x) == S.choose(a,S.bit(True{}),S.choose(s,S.bit(True{}),x)) : S.Value}:
  match a:
    case S.Good{S.Bit{True{}}}: {==}
    case S.Good{S.Bit{False{}}}: {==}
    case S.Good{S.Word{_}}: {==}
    case S.Good{S.Limit{_,_}}: {==}
    case S.Good{S.Power{_}}: {==}
    case S.Good{S.Flags{_}}: {==}
    case S.Good{S.Int{_,_}}: {==}
    case S.Good{S.Float{_,_}}: {==}
    case S.Good{S.View{_,_,_}}: {==}
    case S.Good{S.Pair{_,_}}: {==}
    case S.Good{S.Buffer{_,_}}: {==}
    case S.Good{S.Table{_}}: {==}
    case S.Good{S.Row{_}}: {==}
    case S.Good{S.PendingRow{_}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{_,_,_}}: {==}
    case S.Fault{}: {==}

def shown_is(+env: G.Env, +s: S.Value, +a: S.Value, +b: S.Value, +c: S.Value, +next: S.Value) ->
  {shown(env,s,a,b,c,next) == visit(env,s,a,b,c,next) : S.Value}:
  +v0 = G.lookup(env,B.v0())
  +v2 = G.lookup(env,B.v2())
  +v4 = G.lookup(env,B.v4())
  +v5 = G.lookup(env,B.v5())
  +named = S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.widen32(v5),S.word(11n)))),v2),
      S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v4,2n)),S.word(10n)))
  +more = S.seq(S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.widen32(v5),S.word(6n))),next)
  %either(named,s,more) : {shown(env,s,a,b,c,next) ==
    S.choose(S.binary(S.SignedGe32{},S.Exact{},v5,S.word(0n)),_,
      S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},a,b),c)) : S.Value}
  {==}

def step_is(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env, +p: S.Policy) ->
  {run(S.Visit{sub,rest},p,env) ==
   visit(env,called(sub,p,side(env,p)),called(sub,p,child(env,p,7n)),called(sub,p,child(env,p,8n)),
     called(sub,p,child(env,p,9n)),run(rest,p,moved(env))) : S.Value}:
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
  nothing(G.lookup(env,B.v0()),G.lookup(env,B.v1()),G.lookup(env,B.v2()),G.lookup(env,B.v3()))

def first(+env: G.Env, next: S.Value) -> S.Value:
  +v0 = G.lookup(env,B.v0())
  +v1 = G.lookup(env,B.v1())
  +v2 = G.lookup(env,B.v2())
  +v3 = G.lookup(env,B.v3())
  +v4 = S.apply(~S.index,S.member(v0,4n),v1)
  S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},v1,S.word(0n)),S.binary(S.SignedGt{},S.Exact{},v3,S.word(128n))),S.bit(False{}),
    S.seq(v4,S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v4,2n)),S.word(3n)),S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v4,2n)),S.word(43n))),S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v4,2n)),S.word(1n))),S.bit(False{}),
      S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v4,2n)),S.word(10n)),S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v4,11n)),v2)),S.bit(True{}),
        S.seq(S.member(v4,4n),next)))))

# A call runs the walk of the row it opens.
def query(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env, p: S.Policy) ->
  {entered(S.Query{S.Visit{sub,rest}},env,p) == S.seq(G.lookup(env,B.v0()),S.seq(G.lookup(env,B.v1()),S.seq(G.lookup(env,B.v2()),S.seq(G.lookup(env,B.v3()),
     first(env,G.execute(code(rest),opened(env),p)))))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def query_is(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env, +p: S.Policy) ->
  {called(S.Query{S.Visit{sub,rest}},p,env) == S.seq(G.lookup(env,B.v0()),S.seq(G.lookup(env,B.v1()),S.seq(G.lookup(env,B.v2()),S.seq(G.lookup(env,B.v3()),
     first(env,run(rest,p,opened(env))))))) : S.Value}:
  {==}

def meets(+m: Nat, +links: Nat, +env: G.Env, +p: S.Policy,
          ok: {G.execute(code(S.passes(links,S.schedule(m,1n+links))),opened(env),p) == run(S.passes(links,S.schedule(m,1n+links)),p,opened(env)) : S.Value}) ->
  {entered(S.schedule(1n+m,1n+links),env,p) == called(S.schedule(1n+m,1n+links),p,env) : S.Value}:
  +sub = S.schedule(m,1n+links)
  +rest = S.passes(links,sub)
  %Equal.sym(S.Value,entered(S.Query{S.Visit{sub,rest}},env,p),S.seq(G.lookup(env,B.v0()),S.seq(G.lookup(env,B.v1()),S.seq(G.lookup(env,B.v2()),S.seq(G.lookup(env,B.v3()),
     first(env,G.execute(code(rest),opened(env),p)))))),query(sub,rest,env,p)) : {_ == called(S.Query{S.Visit{sub,rest}},p,env) : S.Value}
  %Equal.sym(S.Value,G.execute(code(rest),opened(env),p),run(rest,p,opened(env)),ok) :
    {S.seq(G.lookup(env,B.v0()),S.seq(G.lookup(env,B.v1()),S.seq(G.lookup(env,B.v2()),S.seq(G.lookup(env,B.v3()),first(env,_))))) == called(S.Query{S.Visit{sub,rest}},p,env) : S.Value}
  query_is(sub,rest,env,p)

# One visit, once its calls and the next visit are known to agree.
def turn(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env, +p: S.Policy,
         s: {entered(sub,side(env,p),p) == called(sub,p,side(env,p)) : S.Value},
         a: {entered(sub,child(env,p,7n),p) == called(sub,p,child(env,p,7n)) : S.Value},
         b: {entered(sub,child(env,p,8n),p) == called(sub,p,child(env,p,8n)) : S.Value},
         c: {entered(sub,child(env,p,9n),p) == called(sub,p,child(env,p,9n)) : S.Value},
         ok: {G.execute(code(rest),moved(env),p) == run(rest,p,moved(env)) : S.Value}) ->
  {G.execute(code(S.Visit{sub,rest}),env,p) == run(S.Visit{sub,rest},p,env) : S.Value}:
  +cs = called(sub,p,side(env,p))
  +c7 = called(sub,p,child(env,p,7n))
  +c8 = called(sub,p,child(env,p,8n))
  +c9 = called(sub,p,child(env,p,9n))
  +next = run(rest,p,moved(env))
  %s : {G.execute(code(S.Visit{sub,rest}),env,p) == visit(env,_,c7,c8,c9,next) : S.Value}
  %a : {G.execute(code(S.Visit{sub,rest}),env,p) == visit(env,entered(sub,side(env,p),p),_,c8,c9,next) : S.Value}
  %b : {G.execute(code(S.Visit{sub,rest}),env,p) == visit(env,entered(sub,side(env,p),p),entered(sub,child(env,p,7n),p),_,c9,next) : S.Value}
  %c : {G.execute(code(S.Visit{sub,rest}),env,p) == visit(env,entered(sub,side(env,p),p),entered(sub,child(env,p,7n),p),entered(sub,child(env,p,8n),p),_,next) : S.Value}
  %ok : {G.execute(code(S.Visit{sub,rest}),env,p) == visit(env,entered(sub,side(env,p),p),entered(sub,child(env,p,7n),p),entered(sub,child(env,p,8n),p),entered(sub,child(env,p,9n),p),_) : S.Value}
  %shown_is(env,entered(sub,side(env,p),p),entered(sub,child(env,p,7n),p),entered(sub,child(env,p,8n),p),entered(sub,child(env,p,9n),p),G.execute(code(rest),moved(env),p)) :
    {G.execute(code(S.Visit{sub,rest}),env,p) == _ : S.Value}
  one(sub,rest,env,p)

def walked(n: Nat, k: Nat, +links: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(code(S.passes(k,S.schedule(n,1n+links))),env,p) == run(S.passes(k,S.schedule(n,1n+links)),p,env) : S.Value}:
  match n k:
    case _ 0n: {==}
    case 0n 1n+ +j:
      turn(S.NoChild{},S.passes(j,S.NoChild{}),env,p,none(side(env,p),p),none(child(env,p,7n),p),none(child(env,p,8n),p),none(child(env,p,9n),p),
        walked(0n,j,links,moved(env),p))
    case 1n+ +m 1n+ +j:
      +sub = S.schedule(1n+m,1n+links)
      turn(sub,S.passes(j,sub),env,p,
        meets(m,links,side(env,p),p,walked(m,links,links,opened(side(env,p)),p)),
        meets(m,links,child(env,p,7n),p,walked(m,links,links,opened(child(env,p,7n)),p)),
        meets(m,links,child(env,p,8n),p,walked(m,links,links,opened(child(env,p,8n)),p)),
        meets(m,links,child(env,p,9n),p,walked(m,links,links,opened(child(env,p,9n)),p)),
        walked(1n+m,j,links,moved(env),p))

def met(n: Nat, +links: Nat, +env: G.Env, +p: S.Policy) ->
  {entered(S.schedule(n,1n+links),env,p) == called(S.schedule(n,1n+links),p,env) : S.Value}:
  match n:
    case 0n: none(env,p)
    case 1n+ +m: meets(m,links,env,p,walked(m,links,links,opened(env),p))

def modeled(+plan: S.Schedule, +env: G.Env) -> S.Value:
  B.search(plan,G.lookup(env,B.v0()),G.lookup(env,B.v1()),G.lookup(env,B.v2()),G.lookup(env,B.v3()),G.lookup(env,B.v4()),G.lookup(env,B.v5()))

def blank(+env: G.Env) -> G.Env:
  G.Bind{B.v5(),S.Fault{},G.Bind{B.v4(),S.Fault{},env}}

def model(plan: S.Schedule, +env: G.Env) ->
  {modeled(plan,env) == run(plan,S.Exact{},env) : S.Value}:
  match plan:
    case S.Query{S.Visit{+sub,+rest}}:
      %model(rest,opened(env)) : {modeled(S.Query{S.Visit{sub,rest}},env) ==
        S.seq(G.lookup(env,B.v0()),S.seq(G.lookup(env,B.v1()),S.seq(G.lookup(env,B.v2()),S.seq(G.lookup(env,B.v3()),first(env,_))))) : S.Value}
      {==}
    case S.Visit{+sub,+rest}:
      +s = blank(side(env,S.Exact{}))
      +a = blank(child(env,S.Exact{},7n))
      +b = blank(child(env,S.Exact{},8n))
      +c = blank(child(env,S.Exact{},9n))
      +next = moved(env)
      %model(sub,s) : {modeled(S.Visit{sub,rest},env) == visit(env,_,run(sub,S.Exact{},a),run(sub,S.Exact{},b),run(sub,S.Exact{},c),run(rest,S.Exact{},next)) : S.Value}
      %model(sub,a) : {modeled(S.Visit{sub,rest},env) == visit(env,modeled(sub,s),_,run(sub,S.Exact{},b),run(sub,S.Exact{},c),run(rest,S.Exact{},next)) : S.Value}
      %model(sub,b) : {modeled(S.Visit{sub,rest},env) == visit(env,modeled(sub,s),modeled(sub,a),_,run(sub,S.Exact{},c),run(rest,S.Exact{},next)) : S.Value}
      %model(sub,c) : {modeled(S.Visit{sub,rest},env) == visit(env,modeled(sub,s),modeled(sub,a),modeled(sub,b),_,run(rest,S.Exact{},next)) : S.Value}
      %model(rest,next) : {modeled(S.Visit{sub,rest},env) == visit(env,modeled(sub,s),modeled(sub,a),modeled(sub,b),modeled(sub,c),_) : S.Value}
      {==}
    case S.Query{S.Query{t}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}
