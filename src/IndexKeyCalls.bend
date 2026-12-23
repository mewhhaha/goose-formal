import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Contracts.bend as E
import ./Capture.bend as C
import ./Requires.bend as R
import ./Model.bend as M
import ./IndexKey.bend as K
import ./Unwrap.bend as U
import ./UnwrapCalls.bend as H
import ./IndexKeyModel.bend as Q
import ./IndexKeySource.bend as P
import ./ChildWalk.bend as V
import ./WideCast.bend as L
import ./IndexKeyTranslation.bend as T

# The caller with a test of the callee's condition before each walk.
def tree() -> G.Expr:
  E.enforce(C.tree(),R.rules())

# The entry condition of the first call is the caller's own.
def fits(+r: S.Value, +w: S.Value) -> S.Value:
  S.check_guarded(w,S.member(r,4n),7n,True{},10n,True{},S.member(r,5n),S.DirectChild{})

def called(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value) -> S.Value:
  S.seq(r,S.seq(w,S.choose(fits(r,w),
    S.seq(w,G.execute(T.casts(T.size(r),T.size(r)),T.entry(T.scope(r,s,k,w)),S.Exact{})),S.Fault{})))

def entry(+r: S.Value, +w: S.Value, +env: G.Env) -> G.Env:
  G.Bind{21n,w,G.Bind{20n,w,G.Bind{19n,r,env}}}

def walked(+r: S.Value, +w: S.Value, +env: G.Env) -> S.Value:
  S.seq(r,S.seq(w,S.choose(S.check_path(w,S.member(r,4n),7n,True{},H.gate()),
    S.seq(w,G.execute(T.derefs(T.size(r)),entry(r,w,env),S.Exact{})),S.Fault{})))

def second(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +x: S.Value) -> S.Value:
  walked(r,T.child(T.scope(r,s,k,w),x),T.before(T.scope(r,s,k,w),x))

def named(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value) ->
  {G.eval(tree(),T.scope(r,s,k,w),S.Exact{}) ==
   T.caller(T.scope(r,s,k,w),called(r,s,k,w),second(r,s,k,w,called(r,s,k,w))) : S.Value}:
  {==}

def linked(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +x: S.Value, +y: S.Value,
           one: {called(r,s,k,w) == x : S.Value}, two: {second(r,s,k,w,x) == y : S.Value}) ->
  {G.eval(tree(),T.scope(r,s,k,w),S.Exact{}) == T.caller(T.scope(r,s,k,w),x,y) : S.Value}:
  %two : {G.eval(tree(),T.scope(r,s,k,w),S.Exact{}) == T.caller(T.scope(r,s,k,w),x,_) : S.Value}
  %one : {G.eval(tree(),T.scope(r,s,k,w),S.Exact{}) == T.caller(T.scope(r,s,k,w),_,second(r,s,k,w,_)) : S.Value}
  named(r,s,k,w)

def allowed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +env: G.Env, +i: Nat) ->
  {walked(P.program(xs,ys,zs),S.word(i),env) == M.callee2(P.program(xs,ys,zs),S.word(i)) : S.Value}:
  +r = P.program(xs,ys,zs)
  +n = S.visits(S.table(xs))
  +u = K.unwrap(n,xs,i)
  +v = G.execute(T.derefs(n),entry(r,S.word(i),env),S.Exact{})
  +w = M.walk1(n,r,S.word(i),S.word(i))
  +walk = P.derefs(n,xs,ys,zs,i,i)
  %Equal.sym(S.Value,w,u,walk) : {walked(r,S.word(i),env) == _ : S.Value}
  %Equal.sym(S.Value,v,u,Equal.trans(S.Value,v,w,u,T.deref(n,entry(r,S.word(i),env),S.Exact{}),walk)) :
    {S.choose(S.bit(S.acyclic(1n+S.rows(xs),xs,7n,True{},H.gate(),Nil{},i)),_,S.Fault{}) == u : S.Value}
  H.kept(xs,i)

def walk(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +env: G.Env, v: S.Value, ok: U.Shape(v)) ->
  {walked(P.program(xs,ys,zs),v,env) == M.callee2(P.program(xs,ys,zs),v) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Word{+i}}: allowed(xs,ys,zs,env,i)
    case S.Good{S.Bit{_}}: match ok:
    case S.Good{S.Limit{_,_}}: match ok:
    case S.Good{S.Power{_}}: match ok:
    case S.Good{S.Flags{_}}: match ok:
    case S.Good{S.Int{_,_}}: match ok:
    case S.Good{S.Float{_,_}}: match ok:
    case S.Good{S.View{_,_,_}}: match ok:
    case S.Good{S.Pair{_,_}}: match ok:
    case S.Good{S.Buffer{_,_}}: match ok:
    case S.Good{S.Table{_}}: match ok:
    case S.Good{S.Row{_}}: match ok:
    case S.Good{S.PendingRow{_}}: match ok:
    case S.Good{S.EmptyRecord{}}: match ok:
    case S.Good{S.Field{_,_,_}}: match ok:

def child(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +s: S.Value, +k: S.Value, +w: S.Value,
          v: S.Value, ok: U.Shape(v)) -> U.Shape(T.child(T.scope(P.program(xs,ys,zs),s,k,w),v)):
  match v:
    case S.Fault{}: Unit{}
    case S.Good{S.Word{+i}}: H.linked(Nat.is_lt(i,S.rows(xs)),S.cell(S.row_at(xs,i),7n))
    case S.Good{S.Bit{_}}: match ok:
    case S.Good{S.Limit{_,_}}: match ok:
    case S.Good{S.Power{_}}: match ok:
    case S.Good{S.Flags{_}}: match ok:
    case S.Good{S.Int{_,_}}: match ok:
    case S.Good{S.Float{_,_}}: match ok:
    case S.Good{S.View{_,_,_}}: match ok:
    case S.Good{S.Pair{_,_}}: match ok:
    case S.Good{S.Buffer{_,_}}: match ok:
    case S.Good{S.Table{_}}: match ok:
    case S.Good{S.Row{_}}: match ok:
    case S.Good{S.PendingRow{_}}: match ok:
    case S.Good{S.EmptyRecord{}}: match ok:
    case S.Good{S.Field{_,_,_}}: match ok:

# The guard on the first call has already succeeded.
def started(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +s: S.Value, +k: S.Value, +i: Nat,
            ok: {S.bit(V.valid(S.visits(S.table(xs)),xs,ys,i)) == S.bit(True{}) : S.Value}) ->
  {called(P.program(xs,ys,zs),s,k,S.word(i)) == T.called(P.program(xs,ys,zs),s,k,S.word(i),S.Exact{}) : S.Value}:
  +r = P.program(xs,ys,zs)
  +n = S.visits(S.table(xs))
  +v = G.execute(T.casts(n,n),T.entry(T.scope(r,s,k,S.word(i))),S.Exact{})
  %Equal.sym(S.Value,S.bit(V.valid(n,xs,ys,i)),S.bit(True{}),ok) : {S.choose(_,v,S.Fault{}) == v : S.Value}
  {==}

def checked(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +s: S.Value, +k: S.Value, +i: Nat, +x: S.Value, +out: S.Value,
            ok: {S.bit(V.valid(S.visits(S.table(xs)),xs,ys,i)) == S.bit(True{}) : S.Value},
            shape: U.Shape(x), one: {M.callee0(P.program(xs,ys,zs),S.word(i)) == x : S.Value},
            two: {T.caller(T.scope(P.program(xs,ys,zs),s,k,S.word(i)),x,
              M.callee2(P.program(xs,ys,zs),T.child(T.scope(P.program(xs,ys,zs),s,k,S.word(i)),x))) == out : S.Value}) ->
  {G.eval(tree(),T.scope(P.program(xs,ys,zs),s,k,S.word(i)),S.Exact{}) == out : S.Value}:
  +r = P.program(xs,ys,zs)
  +w = S.word(i)
  +env = T.scope(r,s,k,w)
  +v = T.called(r,s,k,w,S.Exact{})
  %two : {G.eval(tree(),env,S.Exact{}) == _ : S.Value}
  linked(r,s,k,w,x,M.callee2(r,T.child(env,x)),
    Equal.trans(S.Value,called(r,s,k,w),v,x,started(xs,ys,zs,s,k,i,ok),
      Equal.trans(S.Value,v,M.callee0(r,w),x,T.looped(r,s,k,w,S.Exact{}),one)),
    walk(xs,ys,zs,T.before(env,x),T.child(env,x),child(xs,ys,zs,s,k,w,x,shape)))

# The second condition needs no assumption, because a failed walk
# faults in either tree.
def calls(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat,
          ok: {S.bit(V.valid(S.visits(S.table(xs)),xs,ys,i)) == S.bit(True{}) : S.Value}) ->
  {G.eval(tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}) == G.eval(C.tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}) : S.Value}:
  +n = S.visits(S.table(xs))
  +x = L.scan(n,xs,ys,i)
  +out = K.result(xs,ys,zs,fs,b,c,i)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}),out,T.source(xs,ys,zs,fs,a,b,c,i,S.Exact{})) :
    {G.eval(tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}) == _ : S.Value}
  %T.inputs(xs,ys,zs,fs,a,b,c,i) : {G.eval(tree(),_,S.Exact{}) == out : S.Value}
  checked(xs,ys,zs,P.facts(fs),Q.state(a,b,c),i,x,out,ok,Q.cast(n,xs,ys,i),T.started(xs,ys,zs,fs,a,b,c,i),
    T.continued(xs,ys,zs,fs,a,b,c,i,x,out,Q.joined(xs,ys,zs,fs,a,b,c,i)))
