import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./IndexKey.bend as K
import ./ArrayPath.bend as A
import ./ArrayPathModel.bend as Q
import ./ArrayPathValue.bend as V

# Both walks run the same body in different scopes. Prove the walk for
# an arbitrary scope, then name the two results in the caller's code.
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
  G.walk(n,6n,part(C.body1(),0n),part(C.body1(),1n),part(C.body1(),2n),part(C.body1(),3n),part(C.body1(),4n))

def left(env: G.Env) -> S.Value:
  G.execute(part(C.body1(),3n),env,S.Exact{})

def hop(+env: G.Env, next: S.Value) -> S.Value:
  S.choose(G.execute(part(C.body1(),0n),env,S.Exact{}),S.seq(left(env),next),G.lookup(env,6n))

def skip(+n: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(derefs(1n+n),env,p) == hop(env,G.execute(derefs(n),G.Bind{6n,left(env),env},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def deref(n: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(derefs(n),env,p) == M.walk1(n,G.lookup(env,4n),G.lookup(env,5n),G.lookup(env,6n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %deref(k,G.Bind{6n,left(env),env},p) : {G.execute(derefs(1n+k),env,p) == hop(env,_) : S.Value}
      skip(k,env,p)

# Replace the first call by the name 64 and the second by 65.
def cut(t: G.Expr, first: Bool) -> G.Expr:
  match t:
    case G.Block{x}: G.Block{cut(x,first)}
    case G.Let{slot,G.Call{1n,_},rest}: G.Let{slot,G.Name{Bool.pick(Nat,first,64n,65n)},cut(rest,False{})}
    case G.Let{slot,rhs,rest}: G.Let{slot,rhs,cut(rest,first)}
    case G.If{test,yes,no}:
      +first = first
      G.If{test,cut(yes,first),cut(no,first)}
    case other: other

def caller(env: G.Env, x: S.Value, y: S.Value) -> S.Value:
  G.execute(cut(C.tree(),True{}),G.Bind{65n,y,G.Bind{64n,x,env}},S.Exact{})

# The bindings that exist where the caller unwraps a member base.
def before(+env: G.Env, +x: S.Value) -> G.Env:
  +one : G.Env = G.Bind{7n,x,env}
  +two : G.Env = G.Bind{8n,G.execute(G.Column{G.Member{0n,4n},G.Pair{G.Name{7n},G.Integer{2n}}},one,S.Exact{}),one}
  G.Bind{9n,G.execute(G.Column{G.Member{0n,4n},G.Pair{G.Name{7n},G.Integer{11n}}},two,S.Exact{}),two}

def child(+env: G.Env, +x: S.Value) -> S.Value:
  S.widen32(S.apply(~S.column,S.member(G.lookup(env,0n),4n),S.apply(~S.pair,x,S.word(7n))))

def entry(+r: S.Value, +w: S.Value, env: G.Env) -> G.Env:
  G.Bind{6n,w,G.Bind{5n,w,G.Bind{4n,r,env}}}

# Keep the arguments abstract here. A concrete table would let the
# checker unroll the first visit in every copy of a loop result.
def scope(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value) -> G.Env:
  G.Bind{3n,w,G.Bind{2n,k,G.Bind{1n,s,G.Bind{0n,r,G.EmptyEnv{}}}}}

def size(+r: S.Value) -> Nat:
  S.visits(S.member(r,4n))

def walked(+r: S.Value, +w: S.Value, +env: G.Env, p: S.Policy) -> S.Value:
  S.seq(r,S.seq(w,S.seq(w,G.execute(derefs(size(r)),entry(r,w,env),p))))

def second(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +x: S.Value, p: S.Policy) -> S.Value:
  walked(r,child(scope(r,s,k,w),x),before(scope(r,s,k,w),x),p)

def named(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, p: S.Policy) ->
  {G.eval(C.tree(),scope(r,s,k,w),p) ==
   caller(scope(r,s,k,w),walked(r,w,scope(r,s,k,w),p),second(r,s,k,w,walked(r,w,scope(r,s,k,w),p),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def looped(+r: S.Value, +w: S.Value, +env: G.Env, +p: S.Policy) ->
  {walked(r,w,env,p) == M.callee0(r,w) : S.Value}:
  %deref(size(r),entry(r,w,env),p) : {walked(r,w,env,p) == S.seq(r,S.seq(w,S.seq(w,_))) : S.Value}
  {==}

def linked(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +x: S.Value, +y: S.Value, +p: S.Policy,
           one: {walked(r,w,scope(r,s,k,w),p) == x : S.Value}, two: {second(r,s,k,w,x,p) == y : S.Value}) ->
  {G.eval(C.tree(),scope(r,s,k,w),p) == caller(scope(r,s,k,w),x,y) : S.Value}:
  %two : {G.eval(C.tree(),scope(r,s,k,w),p) == caller(scope(r,s,k,w),x,_) : S.Value}
  %one : {G.eval(C.tree(),scope(r,s,k,w),p) == caller(scope(r,s,k,w),_,second(r,s,k,w,_,p)) : S.Value}
  named(r,s,k,w,p)

def finished(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +x: S.Value, +out: S.Value, +p: S.Policy,
             one: {M.callee0(r,w) == x : S.Value}, two: {caller(scope(r,s,k,w),x,M.callee0(r,child(scope(r,s,k,w),x))) == out : S.Value}) ->
  {G.eval(C.tree(),scope(r,s,k,w),p) == out : S.Value}:
  %two : {G.eval(C.tree(),scope(r,s,k,w),p) == _ : S.Value}
  linked(r,s,k,w,x,M.callee0(r,child(scope(r,s,k,w),x)),p,
    Equal.trans(S.Value,walked(r,w,scope(r,s,k,w),p),M.callee0(r,w),x,looped(r,w,scope(r,s,k,w),p),one),
    looped(r,child(scope(r,s,k,w),x),before(scope(r,s,k,w),x),p))

# The caller with the first result named is the function that the
# specification proof binds to that result.
def continued(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat, +x: S.Value, +out: S.Value,
              ok: {S.bind(x,+v => V.tail(~M.callee0,Q.program(xs,ys,zs),xs,ys,zs,fs,a,b,c,v)) == out : S.Value}) ->
  {caller(scope(Q.program(xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i)),x,
     M.callee0(Q.program(xs,ys,zs),child(scope(Q.program(xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i)),x))) == out : S.Value}:
  ok

def started(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.callee0(Q.program(xs,ys,zs),S.word(i)) == K.unwrap(S.visits(S.table(xs)),xs,i) : S.Value}:
  Q.derefs(S.visits(S.table(xs)),xs,ys,zs,i,i)

def inputs(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {scope(Q.program(xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i)) == C.inputs(xs,ys,zs,fs,a,b,c,i) : G.Env}:
  {==}

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),p) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +x = K.unwrap(S.visits(S.table(xs)),xs,i)
  +out = A.result(xs,ys,zs,fs,b,c,i)
  %inputs(xs,ys,zs,fs,a,b,c,i) : {G.eval(C.tree(),_,p) == out : S.Value}
  finished(Q.program(xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i),x,out,p,started(xs,ys,zs,i),
    continued(xs,ys,zs,fs,a,b,c,i,x,out,V.joined(~M.callee0,Q.program(xs,ys,zs),xs,ys,zs,fs,a,b,c,i,+t => Q.derefs(1n+S.rows(xs),xs,ys,zs,t,t))))
