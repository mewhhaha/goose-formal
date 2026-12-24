import Base
import ./Bits.bend as B
import ./Capture.bend as Ca
import ./Goose.bend as G
import ./LebWrite.bend as E
import ./LocationCases.bend as X
import ./LocationKnown.bend as Kn
import ./LocationLine.bend as Li
import ./LocationPath.bend as P
import ./LocationRest.bend as K
import ./LocationSource.bend as Src
import ./LocationTrip.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z

# The captured tree with its loop spelled out for a number of visits.
def spelled(t: G.Expr,+loop: G.Expr) -> G.Expr:
  match t:
    case G.Passes{a,b,c,d,e,f,g}: loop
    case G.Let{s,x,y}: G.Let{s,spelled(x,loop),spelled(y,loop)}
    case G.If{x,y,z}: G.If{x,spelled(y,loop),spelled(z,loop)}
    case G.Return{x}: G.Return{spelled(x,loop)}
    case G.Block{x}: G.Block{spelled(x,loop)}
    case other: other

def after(t: G.Expr) -> G.Expr:
  match t:
    case G.Let{s,x,y}: y
    case G.Return{x}: x
    case G.Block{x}: x
    case other: other

def then(t: G.Expr) -> G.Expr:
  match t:
    case G.If{x,y,z}: y
    case other: other

def else(t: G.Expr) -> G.Expr:
  match t:
    case G.If{x,y,z}: z
    case other: other

def tree(+n: Nat) -> G.Expr: spelled(Ca.tree(),Src.loop(n))
# The branch of a known token, of its known file, and what follows the loop.
def token(+n: Nat) -> G.Expr: after(after(else(after(tree(n)))))
def file(+n: Nat) -> G.Expr: after(after(then(token(n))))
def loop(+n: Nat) -> G.Expr: after(after(after(after(after(after(file(n)))))))
def last(+n: Nat) -> G.Expr: after(loop(n))

def record(+p: X.Program) -> S.Value:
  S.put(0n,S.view(X.bytes(p)),S.put(2n,S.table(X.sources(p)),S.put(3n,S.table(X.tokens(p)),S.blank())))

def env(+p: X.Program,+t: Nat,+xs: List<&2,Nat>) -> G.Env:
  G.Bind{2n,S.buffer(xs),G.Bind{1n,S.word(t),G.Bind{0n,record(p),G.EmptyEnv{}}}}

def prepares(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+m: Nat) ->
  {G.eval(Ca.tree(),env(p,t,xs),S.Modulo{m}) == G.execute(tree(1n+S.count(X.bytes(p))),env(p,t,xs),S.Modulo{m}) : S.Value}:
  match p:
    case X.Holding{text,sources,tokens,r,d0,h0,d1,h1,d2,h2}: {==}

def shape(+n: Nat) -> {loop(1n+n) == G.Let{9n,Src.loop(1n+n),last(1n+n)} : G.Expr}: {==}

# What follows the loop, for a value of the loop.
def finish(+k: Nat,+env: G.Env,+m: Nat,+v: S.Value) -> S.Value:
  S.seq(v,G.execute(last(1n+k),G.Bind{9n,v,env},S.Modulo{m}))

def stages(+k: Nat,+env: G.Env,+m: Nat) ->
  {G.execute(loop(1n+k),env,S.Modulo{m}) == finish(k,env,m,G.execute(Src.loop(1n+k),env,S.Modulo{m})) : S.Value}: {==}

# Two colons and two numbers behind the bytes of a buffer.
def writes(+x: S.Value,+l: Nat,+c: Nat) -> S.Value:
  +a = S.apply(~S.push,x,S.Good{S.Word{58n}})
  +b = S.apply(~S.splice,a,S.Good{S.Buffer{[],S.signed_digits(l)}})
  +d = S.apply(~S.push,b,S.Good{S.Word{58n}})
  +e = S.apply(~S.splice,d,S.Good{S.Buffer{[],S.signed_digits(c)}})
  S.seq(a,S.seq(b,S.seq(d,S.seq(e,e))))

def written(+k: Nat,+env: G.Env,+m: Nat,+l: Nat,+c: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+hold: {G.lookup(env,2n) == S.Good{S.Buffer{xs,ys}} : S.Value}) ->
  {finish(k,env,m,S.Good{S.Pair{S.Word{l},S.Word{c}}}) == S.Good{S.Buffer{xs,Li.tailed(ys,l,c)}} : S.Value}:
  %Equal.sym(S.Value,G.lookup(env,2n),S.Good{S.Buffer{xs,ys}},hold) : {writes(_,l,c) == S.Good{S.Buffer{xs,Li.tailed(ys,l,c)}} : S.Value}
  +left = S.concat(S.append(ys,58n),S.signed_digits(l))
  %E.last(ys,58n) : {S.Good{S.Buffer{xs,S.concat(S.append(left,58n),S.signed_digits(c))}} ==
    S.Good{S.Buffer{xs,S.concat(S.concat(S.concat(_,S.signed_digits(l)),[58n]),S.signed_digits(c))}} : S.Value}
  %E.last(left,58n) : {S.Good{S.Buffer{xs,S.concat(S.append(left,58n),S.signed_digits(c))}} == S.Good{S.Buffer{xs,S.concat(_,S.signed_digits(c))}} : S.Value}
  {==}

def picks(+a: Bool,+b: Bool,+h: Bool,+k: Nat,+env: G.Env,+m: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+x: S.Value,+u: S.Value,+v: S.Value,
          end: {finish(k,env,m,x) == K.shown(xs,ys,x) : S.Value},on: {finish(k,env,m,u) == K.shown(xs,ys,u) : S.Value},
          line: {finish(k,env,m,v) == K.shown(xs,ys,v) : S.Value}) ->
  {finish(k,env,m,Q.pick(a,b,h,x,u,v)) == K.shown(xs,ys,Q.pick(a,b,h,x,u,v)) : S.Value}:
  match a b h:
    case True{} _ _: end
    case False{} False{} _: {==}
    case False{} True{} True{}: line
    case False{} True{} False{}: on

# Whatever the loop counts, the source writes it like the compiled code.
def finishes(n: Nat,+k: Nat,+env: G.Env,+m: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+xs: List<&2,Nat>,+ys: List<&2,Nat>,
             +hold: {G.lookup(env,2n) == S.Good{S.Buffer{xs,ys}} : S.Value}) ->
  {finish(k,env,m,Q.trip(n,63n,text,l,c,i,e)) == K.shown(xs,ys,Q.trip(n,63n,text,l,c,i,e)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      +next = S.sum(64n,i,1n)
      picks(Q.ended(63n,i,e),Q.within(text,i),Q.breaks(text,i),k,env,m,xs,ys,S.Good{S.Pair{S.Word{l},S.Word{c}}},
        Q.trip(j,63n,text,l,S.sum(64n,c,1n),next,e),Q.trip(j,63n,text,S.sum(64n,l,1n),1n,next,e),
        written(k,env,m,l,c,xs,ys,hold),
        finishes(j,k,env,m,text,l,S.sum(64n,c,1n),next,e,xs,ys,hold),
        finishes(j,k,env,m,text,S.sum(64n,l,1n),1n,next,e,xs,ys,hold))

def rows(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>) -> G.Env:
  G.Bind{4n,S.Good{S.Row{r}},G.Bind{3n,S.Good{S.Row{q}},env(p,t,xs)}}

def cut(+u: Bool,+v: Bool,+xs: List<&2,Nat>,+text: List<&2,Nat>,+a: Nat,+n: Nat) -> S.Value:
  S.apply(~S.splice,S.Good{S.Buffer{xs,[]}},S.part(S.within(v,S.within(u,S.Good{S.View{a,n,text}}))))

# The environment of the loop, with the buffer as it is then.
def counting(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>,+w: S.Value) -> G.Env:
  +e0 : G.Env = G.Bind{6n,S.word(1n),G.Bind{5n,S.word(1n),G.Bind{2n,w,rows(p,t,xs,r,q)}}}
  G.Bind{9n,Src.pair(1n,1n),G.Bind{8n,S.word(B.extend(31n,32n,S.cell(q,1n))),G.Bind{7n,S.word(S.cell(r,2n)),e0}}}

def body(+k: Nat,+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>,+m: Nat,+w: S.Value) -> S.Value:
  S.seq(w,G.execute(loop(1n+k),counting(p,t,xs,r,q,w),S.Modulo{m}))

def splits(+k: Nat,+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>,+m: Nat) ->
  {G.execute(file(1n+k),rows(p,t,xs,r,q),S.Modulo{m}) ==
   body(k,p,t,xs,r,q,m,cut(Nat.is_le(S.cell(r,0n),Kn.end(S.cell(r,0n),S.cell(r,1n))),Nat.is_le(Kn.end(S.cell(r,0n),S.cell(r,1n)),S.count(X.bytes(p))),
     xs,X.bytes(p),S.cell(r,0n),Nat.sub(Kn.end(S.cell(r,0n),S.cell(r,1n)),S.cell(r,0n)))) : S.Value}: {==}

def Known(+u: Bool,+v: Bool,+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>,+m: Nat) -> Type:
  +a = S.cell(r,0n)
  +n = Nat.sub(Kn.end(a,S.cell(r,1n)),a)
  {body(S.count(X.bytes(p)),p,t,xs,r,q,m,cut(u,v,xs,X.bytes(p),a,n)) ==
   S.within(v,S.within(u,Kn.spelled(X.bytes(p),xs,P.path(X.bytes(p),a,n),S.cell(r,2n),S.cell(q,1n)))) : S.Value}

def fits(+text: List<&2,Nat>,+a: Nat,+b: Nat,+eu: {Nat.is_le(a,Kn.end(a,b)) == True{} : Bool},+ev: {Nat.is_le(Kn.end(a,b),S.count(text)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a,Nat.sub(Kn.end(a,b),a)),S.count(text)) == True{} : Bool}:
  %P.exact(a,Kn.end(a,b),P.truth(Nat.is_le(a,Kn.end(a,b)),eu)) : {Nat.is_le(Nat.add(a,_),S.count(text)) == True{} : Bool}
  P.ends(text,a,b,eu,ev)

def runs(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>,+m: Nat,+ys: List<&2,Nat>) ->
  {body(S.count(X.bytes(p)),p,t,xs,r,q,m,S.Good{S.Buffer{xs,ys}}) == Kn.spelled(X.bytes(p),xs,ys,S.cell(r,2n),S.cell(q,1n)) : S.Value}:
  +text = X.bytes(p)
  +k = S.count(text)
  +ev = counting(p,t,xs,r,q,S.Good{S.Buffer{xs,ys}})
  +s = S.cell(r,2n)
  +e = B.extend(31n,32n,S.cell(q,1n))
  Equal.trans(S.Value,G.execute(loop(1n+k),ev,S.Modulo{m}),finish(k,ev,m,G.execute(Src.loop(1n+k),ev,S.Modulo{m})),Kn.spelled(text,xs,ys,s,S.cell(q,1n)),
    stages(k,ev,m),
    %Equal.sym(S.Value,G.execute(Src.loop(1n+k),ev,S.Modulo{m}),Q.trip(1n+k,63n,text,1n,1n,s,e),
      Src.loops(1n+k,m,ev,record(p),text,1n,1n,s,e,{==},{==},{==},{==},{==})) : {finish(k,ev,m,_) == Kn.spelled(text,xs,ys,s,S.cell(q,1n)) : S.Value}
    finishes(1n+k,k,ev,m,text,1n,1n,s,e,xs,ys,{==}))

def known(+u: Bool,+v: Bool,+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>,+m: Nat,
          eu: {Nat.is_le(S.cell(r,0n),Kn.end(S.cell(r,0n),S.cell(r,1n))) == u : Bool},
          ev: {Nat.is_le(Kn.end(S.cell(r,0n),S.cell(r,1n)),S.count(X.bytes(p))) == v : Bool}) -> Known(u,v,p,t,xs,r,q,m):
  match u v:
    case False{} True{}: {==}
    case True{} False{}: {==}
    case False{} False{}: {==}
    case True{} True{}:
      +text = X.bytes(p)
      +a = S.cell(r,0n)
      +n = Nat.sub(Kn.end(a,S.cell(r,1n)),a)
      %Equal.sym(Bool,Nat.is_le(Nat.add(a,n),S.count(text)),True{},fits(text,a,S.cell(r,1n),eu,ev)) :
        {body(S.count(text),p,t,xs,r,q,m,S.apply(~S.splice,S.Good{S.Buffer{xs,[]}},S.within(_,S.Good{S.Buffer{[],P.path(text,a,n)}}))) ==
         Kn.spelled(text,xs,P.path(text,a,n),S.cell(r,2n),S.cell(q,1n)) : S.Value}
      runs(p,t,xs,r,q,m,P.path(text,a,n))
