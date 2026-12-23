import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./WideCast.bend as L
import ./Contracts.bend as E
import ./Capture.bend as C
import ./Requires.bend as R
import ./Model.bend as M
import ./IndexKey.bend as K
import ./Unwrap.bend as U
import ./UnwrapCalls.bend as H
import ./ArrayPath.bend as A
import ./ArrayPathValue.bend as V

# The array path query runs inside this function. Its body names its
# parameters 18 to 21 and its walk names them 22 to 24. Prove its
# meaning for any scope of the caller.
def program(text: List<&2,Nat>, tokens: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.view(text),S.put(3n,S.table(tokens),S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.put(11n,S.table(zs),S.blank())))))

def unwrap(+r: S.Value, +w: S.Value) -> S.Value:
  S.seq(r,S.seq(w,S.bind(w,+v => M.walk5(S.visits(S.member(r,4n)),r,w,v))))

def derefs(n: Nat, +text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +original: Nat, +i: Nat) ->
  {M.walk5(n,program(text,tokens,xs,ys,zs),S.word(original),S.word(i)) == K.unwrap(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = L.link(xs,i)
      U.visit(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),D.value(xs,i,2n),D.value(xs,i,0n),D.value(xs,i,7n),i,
        +v => M.walk5(k,program(text,tokens,xs,ys,zs),S.word(original),v),K.unwrap(k,xs,j),derefs(k,text,tokens,xs,ys,zs,original,j))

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

def loop(n: Nat) -> G.Expr:
  G.walk(n,24n,part(C.body5(),0n),part(C.body5(),1n),part(C.body5(),2n),part(C.body5(),3n),part(C.body5(),4n))

def left(env: G.Env) -> S.Value:
  G.execute(part(C.body5(),3n),env,S.Exact{})

def hop(+env: G.Env, next: S.Value) -> S.Value:
  S.choose(G.execute(part(C.body5(),0n),env,S.Exact{}),S.seq(left(env),next),G.lookup(env,24n))

def skip(+n: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(loop(1n+n),env,p) == hop(env,G.execute(loop(n),G.Bind{24n,left(env),env},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def looping(n: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(loop(n),env,p) == M.walk5(n,G.lookup(env,22n),G.lookup(env,23n),G.lookup(env,24n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %looping(k,G.Bind{24n,left(env),env},p) : {G.execute(loop(1n+k),env,p) == hop(env,_) : S.Value}
      skip(k,env,p)

# Replace the first call of the walk by the name 64, the second by 65.
def cut(t: G.Expr, first: Bool) -> G.Expr:
  match t:
    case G.Block{x}: G.Block{cut(x,first)}
    case G.Let{slot,G.Call{5n,_},rest}: G.Let{slot,G.Name{Bool.pick(Nat,first,64n,65n)},cut(rest,False{})}
    case G.Let{slot,rhs,rest}: G.Let{slot,rhs,cut(rest,first)}
    case G.If{test,yes,no}:
      +first = first
      G.If{test,cut(yes,first),cut(no,first)}
    case other: other

def scope(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +env: G.Env) -> G.Env:
  G.Bind{21n,w,G.Bind{20n,k,G.Bind{19n,s,G.Bind{18n,r,env}}}}

def caller(env: G.Env, x: S.Value, y: S.Value) -> S.Value:
  G.execute(cut(C.body4(),True{}),G.Bind{65n,y,G.Bind{64n,x,env}},S.Exact{})

# The bindings that exist where the query unwraps a member base.
def before(+env: G.Env, +x: S.Value) -> G.Env:
  +one : G.Env = G.Bind{25n,x,env}
  +two : G.Env = G.Bind{26n,G.execute(G.Column{G.Member{18n,4n},G.Pair{G.Name{25n},G.Integer{2n}}},one,S.Exact{}),one}
  G.Bind{27n,G.execute(G.Column{G.Member{18n,4n},G.Pair{G.Name{25n},G.Integer{11n}}},two,S.Exact{}),two}

def child(+env: G.Env, +x: S.Value) -> S.Value:
  S.widen32(S.apply(~S.column,S.member(G.lookup(env,18n),4n),S.apply(~S.pair,x,S.word(7n))))

def entry(+r: S.Value, +w: S.Value, env: G.Env) -> G.Env:
  G.Bind{24n,w,G.Bind{23n,w,G.Bind{22n,r,env}}}

def size(+r: S.Value) -> Nat:
  S.visits(S.member(r,4n))

# The checked walk tests the walk's own entry condition first.
def walked(checked: Bool, +r: S.Value, +w: S.Value, +env: G.Env, p: S.Policy) -> S.Value:
  match checked:
    case False{}: S.seq(r,S.seq(w,S.seq(w,G.execute(loop(size(r)),entry(r,w,env),p))))
    case True{}: S.seq(r,S.seq(w,S.choose(S.check_path(w,S.member(r,4n),7n,True{},H.gate()),
      S.seq(w,G.execute(loop(size(r)),entry(r,w,env),p)),S.Fault{})))

def body(checked: Bool) -> G.Expr:
  match checked:
    case False{}: C.body4()
    case True{}: E.enforce(C.body4(),R.rules())

def second(+q: Bool, +r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +env: G.Env, +x: S.Value, p: S.Policy) -> S.Value:
  walked(q,r,child(scope(r,s,k,w,env),x),before(scope(r,s,k,w,env),x),p)

def named(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +env: G.Env, p: S.Policy) ->
  {G.eval(C.body4(),scope(r,s,k,w,env),p) ==
   caller(scope(r,s,k,w,env),walked(False{},r,w,scope(r,s,k,w,env),p),second(False{},r,s,k,w,env,walked(False{},r,w,scope(r,s,k,w,env),p),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def guarded(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +env: G.Env) ->
  {G.eval(body(True{}),scope(r,s,k,w,env),S.Exact{}) ==
   caller(scope(r,s,k,w,env),walked(True{},r,w,scope(r,s,k,w,env),S.Exact{}),second(True{},r,s,k,w,env,walked(True{},r,w,scope(r,s,k,w,env),S.Exact{}),S.Exact{})) : S.Value}:
  {==}

# Both walks are the walk of the model.
def looped(+r: S.Value, +w: S.Value, +env: G.Env, +p: S.Policy) -> {walked(False{},r,w,env,p) == unwrap(r,w) : S.Value}:
  %looping(size(r),entry(r,w,env),p) : {walked(False{},r,w,env,p) == S.seq(r,S.seq(w,S.seq(w,_))) : S.Value}
  {==}

def allowed(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +env: G.Env, +i: Nat) ->
  {walked(True{},program(text,tokens,xs,ys,zs),S.word(i),env,S.Exact{}) == unwrap(program(text,tokens,xs,ys,zs),S.word(i)) : S.Value}:
  +r = program(text,tokens,xs,ys,zs)
  +n = S.visits(S.table(xs))
  +u = K.unwrap(n,xs,i)
  +v = G.execute(loop(n),entry(r,S.word(i),env),S.Exact{})
  +w = M.walk5(n,r,S.word(i),S.word(i))
  +walk = derefs(n,text,tokens,xs,ys,zs,i,i)
  %Equal.sym(S.Value,w,u,walk) : {walked(True{},r,S.word(i),env,S.Exact{}) == _ : S.Value}
  %Equal.sym(S.Value,v,u,Equal.trans(S.Value,v,w,u,looping(n,entry(r,S.word(i),env),S.Exact{}),walk)) :
    {S.choose(S.bit(S.acyclic(1n+S.rows(xs),xs,7n,True{},H.gate(),Nil{},i)),_,S.Fault{}) == u : S.Value}
  H.kept(xs,i)

def shaped(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +env: G.Env, v: S.Value, ok: U.Shape(v)) ->
  {walked(True{},program(text,tokens,xs,ys,zs),v,env,S.Exact{}) == unwrap(program(text,tokens,xs,ys,zs),v) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Word{+i}}: allowed(text,tokens,xs,ys,zs,env,i)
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

def under(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +s: S.Value, +k: S.Value, +w: S.Value, +env: G.Env, v: S.Value, ok: U.Shape(v)) ->
  U.Shape(child(scope(program(text,tokens,xs,ys,zs),s,k,w,env),v)):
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

# The query with the first result named is the function that the
# specification proof binds to that result.
def finished(+r: S.Value, +s: S.Value, +k: S.Value, +w: S.Value, +env: G.Env, +all: S.Value, +one: S.Value, two: @+v:S.Value -> S.Value, +x: S.Value, +out: S.Value,
             open: {all == caller(scope(r,s,k,w,env),one,two(one)) : S.Value}, first: {one == x : S.Value}, next: {two(x) == unwrap(r,child(scope(r,s,k,w,env),x)) : S.Value},
             last: {caller(scope(r,s,k,w,env),x,unwrap(r,child(scope(r,s,k,w,env),x))) == out : S.Value}) -> {all == out : S.Value}:
  %last : {all == _ : S.Value}
  %next : {all == caller(scope(r,s,k,w,env),x,_) : S.Value}
  %first : {all == caller(scope(r,s,k,w,env),_,two(_)) : S.Value}
  open

def continued(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat, +env: G.Env, +x: S.Value, +out: S.Value,
              ok: {S.bind(x,+v => V.tail(~unwrap,program(text,tokens,xs,ys,zs),xs,ys,zs,fs,a,b,c,v)) == out : S.Value}) ->
  {caller(scope(program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i),env),x,
     unwrap(program(text,tokens,xs,ys,zs),child(scope(program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i),env),x))) == out : S.Value}:
  ok

def joined(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat, +env: G.Env) ->
  {caller(scope(program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i),env),K.unwrap(1n+S.rows(xs),xs,i),
     unwrap(program(text,tokens,xs,ys,zs),child(scope(program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i),env),K.unwrap(1n+S.rows(xs),xs,i)))) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +n = S.visits(S.table(xs))
  continued(text,tokens,xs,ys,zs,fs,a,b,c,i,env,K.unwrap(n,xs,i),A.result(xs,ys,zs,fs,b,c,i),
    V.joined(~unwrap,program(text,tokens,xs,ys,zs),xs,ys,zs,fs,a,b,c,i,+t => derefs(n,text,tokens,xs,ys,zs,t,t)))

# The query as captured, under either policy.
def source(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat, +env: G.Env, +p: S.Policy) ->
  {G.eval(C.body4(),scope(program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i),env),p) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +r = program(text,tokens,xs,ys,zs)
  +s = V.facts(fs)
  +k = V.state(a,b,c)
  +w = S.word(i)
  +n = S.visits(S.table(xs))
  +x = K.unwrap(n,xs,i)
  +here = scope(r,s,k,w,env)
  finished(r,s,k,w,env,G.eval(C.body4(),here,p),walked(False{},r,w,here,p),+v => second(False{},r,s,k,w,env,v,p),x,A.result(xs,ys,zs,fs,b,c,i),
    named(r,s,k,w,env,p),Equal.trans(S.Value,walked(False{},r,w,here,p),unwrap(r,w),x,looped(r,w,here,p),derefs(n,text,tokens,xs,ys,zs,i,i)),
    looped(r,child(here,x),before(here,x),p),joined(text,tokens,xs,ys,zs,fs,a,b,c,i,env))

# The query with a test of the entry condition before each walk.
def checked(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat, +env: G.Env) ->
  {G.eval(body(True{}),scope(program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i),env),S.Exact{}) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +r = program(text,tokens,xs,ys,zs)
  +s = V.facts(fs)
  +k = V.state(a,b,c)
  +w = S.word(i)
  +n = S.visits(S.table(xs))
  +x = K.unwrap(n,xs,i)
  +here = scope(r,s,k,w,env)
  +one = walked(True{},r,w,here,S.Exact{})
  finished(r,s,k,w,env,G.eval(body(True{}),here,S.Exact{}),one,+v => second(True{},r,s,k,w,env,v,S.Exact{}),x,A.result(xs,ys,zs,fs,b,c,i),
    guarded(r,s,k,w,env),Equal.trans(S.Value,one,unwrap(r,w),x,allowed(text,tokens,xs,ys,zs,here,i),derefs(n,text,tokens,xs,ys,zs,i,i)),
    shaped(text,tokens,xs,ys,zs,before(here,x),child(here,x),under(text,tokens,xs,ys,zs,s,k,w,env,x,U.deref(n,xs,i))),joined(text,tokens,xs,ys,zs,fs,a,b,c,i,env))

def model(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {M.callee0(program(text,tokens,xs,ys,zs),V.facts(fs),V.state(a,b,c),S.word(i)) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}:
  +n = S.visits(S.table(xs))
  +r = program(text,tokens,xs,ys,zs)
  %Equal.sym(S.Value,M.walk5(n,r,S.word(i),S.word(i)),K.unwrap(n,xs,i),derefs(n,text,tokens,xs,ys,zs,i,i)) :
    {S.bind(_,+v => V.tail(~unwrap,r,xs,ys,zs,fs,a,b,c,v)) == A.result(xs,ys,zs,fs,b,c,i) : S.Value}
  V.joined(~unwrap,r,xs,ys,zs,fs,a,b,c,i,+t => derefs(n,text,tokens,xs,ys,zs,t,t))
