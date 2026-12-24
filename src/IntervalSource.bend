import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./IntervalModel.bend as V
import ./BINDINGS.bend as B

# Take the two loop bodies out of the captured tree rather than repeat them.
def after(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{x}: after(x)
    case G.Let{s,x,y}: after(y)
    case G.Rounds{n,x}: x
    case other: other

def yes(e: G.Expr) -> G.Expr:
  match e:
    case G.If{t,x,y}: x
    case _: G.Abort{}

def no(e: G.Expr) -> G.Expr:
  match e:
    case G.If{t,x,y}: y
    case _: G.Abort{}

def short() -> G.Expr:
  after(yes(no(after(B.tree()))))

def long() -> G.Expr:
  after(no(no(after(B.tree()))))

def scan_at(n: Nat, +p: S.Policy, +env: G.Env) -> S.Value:
  V.scan(n,p,S.member(G.lookup(env,B.v0()),6n),G.lookup(env,B.v2()),G.lookup(env,B.v3()),G.lookup(env,B.v6()),G.lookup(env,B.v5()))

def halve_at(n: Nat, +p: S.Policy, +env: G.Env) -> S.Value:
  V.halve(n,p,S.member(G.lookup(env,B.v0()),6n),G.lookup(env,B.v2()),G.lookup(env,B.v7()),G.lookup(env,B.v8()))

def advanced(+env: G.Env, +p: S.Policy) -> G.Env:
  G.Bind{B.v5(),V.add(p,G.lookup(env,B.v5()),S.word(1n)),env}

def scan_round(+env: G.Env, next: S.Value, +p: S.Policy) -> S.Value:
  +t = S.member(G.lookup(env,B.v0()),6n)
  +a = G.lookup(env,B.v3())
  +i = G.lookup(env,B.v5())
  S.choose(S.binary(S.SignedLt{},S.Exact{},i,G.lookup(env,B.v6())),
    S.choose(S.binary(S.Eq{},S.Exact{},V.cell(t,V.add(p,a,i),0n),G.lookup(env,B.v2())),V.add(p,a,i),
      S.seq(V.add(p,i,S.word(1n)),next)),S.boundary(True{},0n))

def scan_step(+child: G.Expr, +env: G.Env, p: S.Policy) ->
  {G.execute(G.Block{G.plug(short(),0n,child)},env,p) == scan_round(env,G.execute(child,advanced(env,p),p),p) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def scan(n: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(G.descend(n,0n,short()),env,p) == scan_at(n,p,env) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %scan(k,advanced(env,p),p) : {G.execute(G.descend(1n+k,0n,short()),env,p) == scan_round(env,_,p) : S.Value}
      scan_step(G.descend(k,0n,short()),env,p)

def read(+env: G.Env, +p: S.Policy) -> G.Env:
  +mid = V.middle(p,G.lookup(env,B.v7()),G.lookup(env,B.v8()))
  G.Bind{B.v10(),V.cell(S.member(G.lookup(env,B.v0()),6n),mid,0n),G.Bind{B.v9(),mid,env}}

def right(+env: G.Env, +p: S.Policy) -> G.Env:
  G.Bind{B.v7(),V.add(p,V.middle(p,G.lookup(env,B.v7()),G.lookup(env,B.v8())),S.word(1n)),read(env,p)}

def left(+env: G.Env, +p: S.Policy) -> G.Env:
  G.Bind{B.v8(),V.middle(p,G.lookup(env,B.v7()),G.lookup(env,B.v8())),read(env,p)}

def halve_round(+env: G.Env, up: S.Value, down: S.Value, +p: S.Policy) -> S.Value:
  +lo = G.lookup(env,B.v7())
  +hi = G.lookup(env,B.v8())
  +x = G.lookup(env,B.v2())
  +mid = V.middle(p,lo,hi)
  +k0 = V.cell(S.member(G.lookup(env,B.v0()),6n),mid,0n)
  S.choose(S.binary(S.SignedLt{},S.Exact{},lo,hi),S.seq(mid,S.seq(k0,S.choose(S.binary(S.Eq{},S.Exact{},k0,x),mid,
    S.choose(S.binary(S.SignedLt{},S.Exact{},k0,x),S.seq(V.add(p,mid,S.word(1n)),up),S.seq(mid,down))))),S.boundary(True{},0n))

def halve_step(+child: G.Expr, +env: G.Env, p: S.Policy) ->
  {G.execute(G.Block{G.plug(long(),0n,child)},env,p) ==
   halve_round(env,G.execute(child,right(env,p),p),G.execute(child,left(env,p),p),p) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def halve(n: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(G.descend(n,0n,long()),env,p) == halve_at(n,p,env) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +child = G.descend(k,0n,long())
      %halve(k,right(env,p),p) : {G.execute(G.descend(1n+k,0n,long()),env,p) == halve_round(env,_,halve_at(k,p,left(env,p)),p) : S.Value}
      %halve(k,left(env,p),p) : {G.execute(G.descend(1n+k,0n,long()),env,p) == halve_round(env,G.execute(child,right(env,p),p),_,p) : S.Value}
      halve_step(child,env,p)

def loop(e: G.Expr, +a: G.Expr) -> G.Expr:
  match e:
    case G.Block{x}: G.Block{loop(x,a)}
    case G.Let{s,x,y}: G.Let{s,x,loop(y,a)}
    case G.Rounds{n,x}: a
    case other: other

# The body with both loops expanded to n rounds.
def opened(e: G.Expr, +a: G.Expr, +b: G.Expr) -> G.Expr:
  match e:
    case G.Block{x}: G.Block{opened(x,a,b)}
    case G.Let{s,x,y}: G.Let{s,x,opened(y,a,b)}
    case G.If{t,x,G.If{u,y,z}}: G.If{t,x,G.If{u,loop(y,a),loop(z,b)}}
    case other: other

def code(+n: Nat) -> G.Expr:
  opened(B.tree(),G.descend(n,0n,short()),G.descend(n,0n,long()))

# The same body with n rounds left to expand. The kernel would unroll
# the literal of the source.
def capped(+n: Nat) -> G.Expr:
  opened(B.tree(),G.Rounds{n,short()},G.Rounds{n,long()})

def expanded(+n: Nat, +env: G.Env) -> {code(n) == G.prepare(capped(n),env) : G.Expr}:
  {==}

def ends(+env: G.Env) -> G.Env:
  +s = S.member(G.lookup(env,B.v0()),5n)
  +i = G.lookup(env,B.v1())
  G.Bind{B.v4(),V.cell(s,i,1n),G.Bind{B.v3(),V.cell(s,i,0n),env}}

def scanning(+env: G.Env) -> G.Env:
  +e = ends(env)
  G.Bind{B.v6(),G.lookup(e,B.v4()),G.Bind{B.v5(),S.word(0n),e}}

def halving(+env: G.Env, +p: S.Policy) -> G.Env:
  +e = ends(env)
  G.Bind{B.v8(),V.add(p,G.lookup(e,B.v3()),G.lookup(e,B.v4())),G.Bind{B.v7(),G.lookup(e,B.v3()),e}}

def shown(+env: G.Env, +p: S.Policy, v: S.Value, w: S.Value) -> S.Value:
  +s = S.member(G.lookup(env,B.v0()),5n)
  +i = G.lookup(env,B.v1())
  +a = V.cell(s,i,0n)
  +c = V.cell(s,i,1n)
  S.seq(a,S.seq(c,S.choose(S.binary(S.Eq{},S.Exact{},c,S.word(0n)),S.boundary(True{},0n),
    S.choose(S.binary(S.SignedLt{},S.Exact{},c,S.word(8n)),S.seq(S.word(0n),S.seq(c,v)),S.seq(a,S.seq(V.add(p,a,c),w))))))

def around(+a: G.Expr, +b: G.Expr, +env: G.Env, p: S.Policy) ->
  {G.execute(opened(B.tree(),a,b),env,p) == shown(env,p,G.execute(a,scanning(env),p),G.execute(b,halving(env,p),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

# The call without its reads of the arguments.
def answer(+n: Nat, +p: S.Policy, +env: G.Env) -> S.Value:
  +o = G.lookup(env,B.v0())
  +i = G.lookup(env,B.v1())
  V.body(True{},n,p,S.member(o,6n),G.lookup(env,B.v2()),V.cell(S.member(o,5n),i,0n),V.cell(S.member(o,5n),i,1n))

def source(+n: Nat, +env: G.Env, +p: S.Policy) -> {G.execute(code(n),env,p) == answer(n,p,env) : S.Value}:
  +a = G.descend(n,0n,short())
  +b = G.descend(n,0n,long())
  %scan(n,scanning(env),p) : {G.execute(code(n),env,p) == shown(env,p,_,halve_at(n,p,halving(env,p))) : S.Value}
  %halve(n,halving(env,p),p) : {G.execute(code(n),env,p) == shown(env,p,G.execute(a,scanning(env),p),_) : S.Value}
  around(a,b,env,p)

# The extracted loops are the same two loops in a checked build.
def model_scan(n: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value, +v6: S.Value) ->
  {B.scan(n,v0,v1,v2,v3,v4,v5,v6) == V.scan(n,S.Exact{},S.member(v0,6n),v2,v3,v6,v5) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +t = S.member(v0,6n)
      +j = V.add(S.Exact{},v3,v5)
      +i = V.add(S.Exact{},v5,S.word(1n))
      %model_scan(k,v0,v1,v2,v3,v4,i,v6) : {B.scan(1n+k,v0,v1,v2,v3,v4,v5,v6) ==
        S.choose(S.binary(S.SignedLt{},S.Exact{},v5,v6),S.choose(S.binary(S.Eq{},S.Exact{},V.cell(t,j,0n),v2),j,S.seq(i,_)),S.boundary(True{},0n)) : S.Value}
      {==}

def model_halve(n: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +v4: S.Value, +v5: S.Value, +v6: S.Value) ->
  {B.halve(n,v0,v1,v2,v3,v4,v5,v6) == V.halve(n,S.Exact{},S.member(v0,6n),v2,v5,v6) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +p : S.Policy = S.Exact{}
      +t = S.member(v0,6n)
      +mid = V.middle(p,v5,v6)
      +k0 = V.cell(t,mid,0n)
      +up = V.add(p,mid,S.word(1n))
      %model_halve(k,v0,v1,v2,v3,v4,up,v6) : {B.halve(1n+k,v0,v1,v2,v3,v4,v5,v6) ==
        S.choose(S.binary(S.SignedLt{},S.Exact{},v5,v6),S.seq(mid,S.seq(k0,S.choose(S.binary(S.Eq{},S.Exact{},k0,v2),mid,
          S.choose(S.binary(S.SignedLt{},S.Exact{},k0,v2),S.seq(up,_),S.seq(mid,V.halve(k,p,t,v2,v5,mid)))))),S.boundary(True{},0n)) : S.Value}
      %model_halve(k,v0,v1,v2,v3,v4,v5,mid) : {B.halve(1n+k,v0,v1,v2,v3,v4,v5,v6) ==
        S.choose(S.binary(S.SignedLt{},S.Exact{},v5,v6),S.seq(mid,S.seq(k0,S.choose(S.binary(S.Eq{},S.Exact{},k0,v2),mid,
          S.choose(S.binary(S.SignedLt{},S.Exact{},k0,v2),S.seq(up,B.halve(k,v0,v1,v2,v3,v4,up,v6)),S.seq(mid,_))))),S.boundary(True{},0n)) : S.Value}
      {==}

# The extracted function around its loops.
def model_shown(+v0: S.Value, +v1: S.Value, +v2: S.Value, v: S.Value, w: S.Value) -> S.Value:
  +a = V.cell(S.member(v0,5n),v1,0n)
  +c = V.cell(S.member(v0,5n),v1,1n)
  S.seq(v0,S.seq(v1,S.seq(v2,S.seq(a,S.seq(c,S.choose(S.binary(S.Eq{},S.Exact{},c,S.word(0n)),S.boundary(True{},0n),
    S.choose(S.binary(S.SignedLt{},S.Exact{},c,S.word(8n)),v,w)))))))

def model_call(+n: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> S.Value:
  +a = V.cell(S.member(v0,5n),v1,0n)
  +c = V.cell(S.member(v0,5n),v1,1n)
  model_shown(v0,v1,v2,B.scan(n,v0,v1,v2,a,c,S.word(0n),c),B.halve(n,v0,v1,v2,a,c,a,V.add(S.Exact{},a,c)))

def model(+n: Nat, +v0: S.Value, +v1: S.Value, +v2: S.Value) ->
  {model_call(n,v0,v1,v2) ==
   V.call(False{},n,S.Exact{},v0,S.member(v0,5n),S.member(v0,6n),v1,v2) : S.Value}:
  +a = V.cell(S.member(v0,5n),v1,0n)
  +c = V.cell(S.member(v0,5n),v1,1n)
  +b = V.add(S.Exact{},a,c)
  +goal = V.call(False{},n,S.Exact{},v0,S.member(v0,5n),S.member(v0,6n),v1,v2)
  %Equal.sym(S.Value,B.scan(n,v0,v1,v2,a,c,S.word(0n),c),V.scan(n,S.Exact{},S.member(v0,6n),v2,a,c,S.word(0n)),model_scan(n,v0,v1,v2,a,c,S.word(0n),c)) :
    {model_shown(v0,v1,v2,_,B.halve(n,v0,v1,v2,a,c,a,b)) == goal : S.Value}
  %Equal.sym(S.Value,B.halve(n,v0,v1,v2,a,c,a,b),V.halve(n,S.Exact{},S.member(v0,6n),v2,a,b),model_halve(n,v0,v1,v2,a,c,a,b)) :
    {model_shown(v0,v1,v2,V.scan(n,S.Exact{},S.member(v0,6n),v2,a,c,S.word(0n)),_) == goal : S.Value}
  {==}

# A limit that is held closed is still that limit.
def paced(k: Nat, +n: Nat) -> {S.paced(k,n) == n : Nat}:
  match k:
    case 0n: {==}
    case 1n+j: paced(j,n)

# Any prepared program. The unrolled one is never run by the checker.
def ran(+e: G.Expr, +c: G.Expr, +env: G.Env, +p: S.Policy, +v: S.Value, same: {c == G.prepare(e,env) : G.Expr},
        ok: {G.execute(c,env,p) == v : S.Value}) -> {G.eval(e,env,p) == v : S.Value}:
  %same : {G.execute(_,env,p) == v : S.Value}
  ok

def past(n: Nat, +l: Nat) -> {S.past(n,l) == l : Nat}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def held(v: S.Value, +n: Nat) -> {S.held(v,n) == n : Nat}:
  past(S.amount(v),n)

def closed(+v0: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +v4: S.Value, +n: Nat) ->
  {S.held(v0,S.held(v1,S.held(v2,S.held(v3,S.held(v4,n))))) == n : Nat}:
  %Equal.sym(Nat,S.held(v4,n),n,held(v4,n)) : {S.held(v0,S.held(v1,S.held(v2,S.held(v3,_)))) == n : Nat}
  %Equal.sym(Nat,S.held(v3,n),n,held(v3,n)) : {S.held(v0,S.held(v1,S.held(v2,_))) == n : Nat}
  %Equal.sym(Nat,S.held(v2,n),n,held(v2,n)) : {S.held(v0,S.held(v1,_)) == n : Nat}
  %Equal.sym(Nat,S.held(v1,n),n,held(v1,n)) : {S.held(v0,_) == n : Nat}
  held(v0,n)

def limit(+v0: S.Value, +v1: S.Value, +v2: S.Value) -> Nat:
  S.held(v0,S.held(v1,S.held(v2,S.held(V.cell(S.member(v0,5n),v1,0n),S.held(V.cell(S.member(v0,5n),v1,1n),65n)))))

def limited(+n: Nat, same: {1n+n == 65n : Nat}, +v0: S.Value, +v1: S.Value, +v2: S.Value) -> {limit(v0,v1,v2) == 1n+n : Nat}:
  Equal.trans(Nat,limit(v0,v1,v2),65n,1n+n,closed(v0,v1,v2,V.cell(S.member(v0,5n),v1,0n),V.cell(S.member(v0,5n),v1,1n),65n),Equal.sym(Nat,1n+n,65n,same))
