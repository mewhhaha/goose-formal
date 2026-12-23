import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./VisitAgreement.bend as V
import ./IndexKeySource.bend as P
import ./IndexKeyModel.bend as Q
import ./IndexKey.bend as K
import ./WideCast.bend as L

# The two loops occur in calls inside a straight-line caller. Prove
# each loop on its own. Then name the two results in the caller's code.
def body() -> G.Expr:
  V.find(C.body1())

def casts(n: Nat, +links: Nat) -> G.Expr:
  G.descend(n,links,body())

def back(env: G.Env) -> G.Env:
  V.frame(body(),env,False{})

def round(env: G.Env, more: S.Value) -> S.Value:
  G.execute(G.plug(body(),0n,G.Name{64n}),G.Bind{64n,more,env},S.Exact{})

def visit(+n: Nat, +links: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(casts(1n+n,links),env,p) == round(env,G.execute(casts(n,links),back(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def cast(n: Nat, +links: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(casts(n,links),env,p) == M.walk3(n,G.lookup(env,4n),G.lookup(env,5n),G.lookup(env,6n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %cast(k,links,back(env),p) : {G.execute(casts(1n+k,links),env,p) == round(env,_) : S.Value}
      visit(k,links,env,p)

def part(t: G.Expr, k: Nat) -> G.Expr:
  match t:
    case G.Block{G.Let{slot,initial,G.Walk{r,t,s,test,stop,found,step,finish}}}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _: G.Abort{}

def derefs(n: Nat) -> G.Expr:
  G.walk(n,21n,part(C.body3(),0n),part(C.body3(),1n),part(C.body3(),2n),part(C.body3(),3n),part(C.body3(),4n))

def left(env: G.Env) -> S.Value:
  G.execute(part(C.body3(),3n),env,S.Exact{})

def hop(+env: G.Env, next: S.Value) -> S.Value:
  S.choose(G.execute(part(C.body3(),0n),env,S.Exact{}),S.seq(left(env),next),G.lookup(env,21n))

def skip(+n: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(derefs(1n+n),env,p) == hop(env,G.execute(derefs(n),G.Bind{21n,left(env),env},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def deref(n: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(derefs(n),env,p) == M.walk1(n,G.lookup(env,19n),G.lookup(env,20n),G.lookup(env,21n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %deref(k,G.Bind{21n,left(env),env},p) : {G.execute(derefs(1n+k),env,p) == hop(env,_) : S.Value}
      skip(k,env,p)

# Replace the two loop calls by the names 64 and 65.
def cut(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{x}: G.Block{cut(x)}
    case G.Let{slot,G.Call{1n,_},rest}: G.Let{slot,G.Name{64n},cut(rest)}
    case G.Let{slot,G.Call{3n,_},rest}: G.Let{slot,G.Name{65n},cut(rest)}
    case G.Let{slot,rhs,rest}: G.Let{slot,rhs,cut(rest)}
    case G.If{test,yes,no}: G.If{test,cut(yes),cut(no)}
    case other: other

def caller(env: G.Env, x: S.Value, y: S.Value) -> S.Value:
  G.execute(cut(C.tree()),G.Bind{65n,y,G.Bind{64n,x,env}},S.Exact{})

# The bindings that exist where the caller unwraps a member base.
def before(+env: G.Env, +x: S.Value) -> G.Env:
  +one : G.Env = G.Bind{13n,x,env}
  +two : G.Env = G.Bind{14n,G.execute(G.Column{G.Member{0n,4n},G.Pair{G.Name{13n},G.Integer{2n}}},one,S.Exact{}),one}
  G.Bind{15n,G.execute(G.Column{G.Member{0n,4n},G.Pair{G.Name{13n},G.Integer{11n}}},two,S.Exact{}),two}

def child(+env: G.Env, +x: S.Value) -> S.Value:
  S.widen32(S.apply(~S.column,S.member(G.lookup(env,0n),4n),S.apply(~S.pair,x,S.word(7n))))

def inside(+env: G.Env, +x: S.Value) -> G.Env:
  +w = child(env,x)
  G.Bind{21n,w,G.Bind{20n,w,G.Bind{19n,G.lookup(env,0n),before(env,x)}}}

def unwrapped(+env: G.Env, +x: S.Value, y: S.Value) -> S.Value:
  +w = child(env,x)
  S.seq(w,S.seq(w,y))

def entry(+env: G.Env) -> G.Env:
  G.Bind{6n,G.lookup(env,3n),G.Bind{5n,G.lookup(env,3n),G.Bind{4n,G.lookup(env,0n),env}}}

# Keep the arguments abstract here. A concrete table would let the
# checker unroll the first visit in every copy of a loop result.
def scope(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value) -> G.Env:
  G.Bind{3n,w,G.Bind{2n,k,G.Bind{1n,s,G.Bind{0n,r,G.EmptyEnv{}}}}}

def size(+r: S.Value) -> Nat:
  S.visits(S.member(r,4n))

def called(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, p: S.Policy) -> S.Value:
  S.seq(r,S.seq(w,S.seq(w,G.execute(casts(size(r),size(r)),entry(scope(r,s,k,w)),p))))

def stripped(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +x: S.Value, p: S.Policy) -> S.Value:
  S.seq(r,unwrapped(scope(r,s,k,w),x,G.execute(derefs(size(r)),inside(scope(r,s,k,w),x),p)))

def named(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, p: S.Policy) ->
  {G.eval(C.tree(),scope(r,s,k,w),p) ==
   caller(scope(r,s,k,w),called(r,s,k,w,p),stripped(r,s,k,w,called(r,s,k,w,p),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

# Replace the first loop, then the second at the result of the first.
def looped(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +p: S.Policy) ->
  {called(r,s,k,w,p) == M.callee0(r,w) : S.Value}:
  %cast(size(r),size(r),entry(scope(r,s,k,w)),p) : {called(r,s,k,w,p) == S.seq(r,S.seq(w,S.seq(w,_))) : S.Value}
  {==}

def climbed(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +x: S.Value, +p: S.Policy) ->
  {stripped(r,s,k,w,x,p) == M.callee2(r,child(scope(r,s,k,w),x)) : S.Value}:
  %deref(size(r),inside(scope(r,s,k,w),x),p) : {stripped(r,s,k,w,x,p) == S.seq(r,unwrapped(scope(r,s,k,w),x,_)) : S.Value}
  {==}

def linked(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +x: S.Value, +y: S.Value, +p: S.Policy,
           one: {called(r,s,k,w,p) == x : S.Value}, two: {stripped(r,s,k,w,x,p) == y : S.Value}) ->
  {G.eval(C.tree(),scope(r,s,k,w),p) == caller(scope(r,s,k,w),x,y) : S.Value}:
  %two : {G.eval(C.tree(),scope(r,s,k,w),p) == caller(scope(r,s,k,w),x,_) : S.Value}
  %one : {G.eval(C.tree(),scope(r,s,k,w),p) == caller(scope(r,s,k,w),_,stripped(r,s,k,w,_,p)) : S.Value}
  named(r,s,k,w,p)

def generic(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +p: S.Policy) ->
  {G.eval(C.tree(),scope(r,s,k,w),p) ==
   caller(scope(r,s,k,w),M.callee0(r,w),M.callee2(r,child(scope(r,s,k,w),M.callee0(r,w)))) : S.Value}:
  linked(r,s,k,w,M.callee0(r,w),M.callee2(r,child(scope(r,s,k,w),M.callee0(r,w))),p,
    looped(r,s,k,w,p),climbed(r,s,k,w,M.callee0(r,w),p))

def finished(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +x: S.Value, +out: S.Value, +p: S.Policy,
             one: {M.callee0(r,w) == x : S.Value}, two: {caller(scope(r,s,k,w),x,M.callee2(r,child(scope(r,s,k,w),x))) == out : S.Value}) ->
  {G.eval(C.tree(),scope(r,s,k,w),p) == out : S.Value}:
  %two : {G.eval(C.tree(),scope(r,s,k,w),p) == _ : S.Value}
  %one : {G.eval(C.tree(),scope(r,s,k,w),p) == caller(scope(r,s,k,w),_,M.callee2(r,child(scope(r,s,k,w),_))) : S.Value}
  generic(r,s,k,w,p)

# The caller with the first result named is the function that the
# specification proof binds to that result.
def continued(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
           +a: Nat, +b: Nat, +c: Bool, +i: Nat, +x: S.Value, +out: S.Value,
              ok: {S.bind(x,+v => Q.tail(xs,ys,zs,fs,a,b,c,v)) == out : S.Value}) ->
  {caller(scope(P.program(xs,ys,zs),P.facts(fs),Q.state(a,b,c),S.word(i)),x,M.callee2(P.program(xs,ys,zs),child(scope(P.program(xs,ys,zs),P.facts(fs),Q.state(a,b,c),S.word(i)),x))) == out : S.Value}:
  ok

def started(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
           +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {M.callee0(P.program(xs,ys,zs),S.word(i)) == L.scan(S.visits(S.table(xs)),xs,ys,i) : S.Value}:
  P.casts(S.visits(S.table(xs)),xs,ys,zs,i,i)

def inputs(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
           +a: Nat, +b: Nat, +c: Bool, +i: Nat) -> {scope(P.program(xs,ys,zs),P.facts(fs),Q.state(a,b,c),S.word(i)) == C.inputs(xs,ys,zs,fs,a,b,c,i) : G.Env}:
  {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
           +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),p) == K.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  %inputs(xs,ys,zs,fs,a,b,c,i) : {G.eval(C.tree(),_,p) == K.result(xs,ys,zs,fs,b,c,i) : S.Value}
  finished(P.program(xs,ys,zs),P.facts(fs),Q.state(a,b,c),S.word(i),L.scan(S.visits(S.table(xs)),xs,ys,i),
    K.result(xs,ys,zs,fs,b,c,i),p,started(xs,ys,zs,fs,a,b,c,i),
    continued(xs,ys,zs,fs,a,b,c,i,L.scan(S.visits(S.table(xs)),xs,ys,i),K.result(xs,ys,zs,fs,b,c,i),Q.joined(xs,ys,zs,fs,a,b,c,i)))
