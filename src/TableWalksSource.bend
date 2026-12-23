import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./TableWalks.bend as A
import ./Unwrap.bend as U

# The model and the source agree on one walk for any table.
def tree(+xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.table(xs),S.blank())

def shaped(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> U.Shape(A.walk(n,xs,i)):
  match n:
    case 0n: Unit{}
    case 1n+ +k:
      +go = Nat.is_eq(D.value(xs,i,1n),18n)
      +v = A.walk(k,xs,A.link(xs,i))
      +row = Bool.pick(S.Value,go,v,S.word(i))
      U.pick(Cmp.is_lt(Z.compare(i,0n)),S.word(i),S.within(Nat.is_lt(i,S.rows(xs)),row),Unit{},
        U.within(Nat.is_lt(i,S.rows(xs)),row,U.pick(go,v,S.word(i),shaped(k,xs,A.link(xs,i)),Unit{})))

def taken(+a: Bool, +i: Nat, +x: S.Value, +y: S.Value, ok: {x == y : S.Value}) ->
  {S.choose(S.bit(a),x,S.word(i)) == Bool.pick(S.Value,a,y,S.word(i)) : S.Value}:
  match a:
    case False{}: {==}
    case True{}: ok

def visit(+sign: Cmp, +inside: Bool, +kind: Nat, +i: Nat, +next: Nat, f: @+v:S.Value -> S.Value, +out: S.Value, ok: {f(S.word(D.wide(next))) == out : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(sign)),S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(kind)),S.word(18n))),
    S.bind(S.widen32(S.within(inside,S.word(next))),f),S.word(i)) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),S.word(i),S.within(inside,Bool.pick(S.Value,Nat.is_eq(kind,18n),out,S.word(i)))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}: taken(Nat.is_eq(kind,18n),i,f(S.word(D.wide(next))),out,ok)
    case GT{} True{}: taken(Nat.is_eq(kind,18n),i,f(S.word(D.wide(next))),out,ok)

def walks(n: Nat, +xs: List<&2,List<&2,Nat>>, +from: S.Value, +i: Nat) ->
  {M.walk1(n,tree(xs),from,S.word(i)) == A.walk(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k: visit(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),D.value(xs,i,1n),i,D.value(xs,i,2n),+v => M.walk1(k,tree(xs),from,v),
      A.walk(k,xs,A.link(xs,i)),walks(k,xs,from,A.link(xs,i)))

def called(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> {M.callee0(tree(xs),S.word(i)) == A.endpoint(xs,i) : S.Value}:
  walks(1n+S.rows(xs),xs,S.word(i),i)

# What the caller does with the endpoint in the first table.
def choice(+x: S.Value, y: S.Value) -> S.Value:
  S.seq(x,S.choose(S.binary(S.SignedLt{},S.Exact{},x,S.word(0n)),S.boundary(True{},0n),y))

def negative(+c: Cmp, +no: S.Value, +x: S.Value, +y: S.Value, ok: {x == y : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(c)),no,x) == Bool.pick(S.Value,Cmp.is_lt(c),no,y) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: ok
    case GT{}: ok

def chosen(v: S.Value, +ys: List<&2,List<&2,Nat>>, p: U.Shape(v)) ->
  {choice(v,M.callee0(tree(ys),v)) == A.then(v,+u => A.next(ys,u)) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Word{+u}}: negative(Z.compare(u,0n),S.boundary(True{},0n),M.callee0(tree(ys),S.word(u)),A.endpoint(ys,u),called(ys,u))
    case S.Good{S.Bit{_}}: match p:
    case S.Good{S.Limit{_,_}}: match p:
    case S.Good{S.Power{_}}: match p:
    case S.Good{S.Flags{_}}: match p:
    case S.Good{S.Int{_,_}}: match p:
    case S.Good{S.Float{_,_}}: match p:
    case S.Good{S.View{_,_,_}}: match p:
    case S.Good{S.Pair{_,_}}: match p:
    case S.Good{S.Buffer{_,_}}: match p:
    case S.Good{S.Table{_}}: match p:
    case S.Good{S.Row{_}}: match p:
    case S.Good{S.PendingRow{_}}: match p:
    case S.Good{S.EmptyRecord{}}: match p:
    case S.Good{S.Field{_,_,_}}: match p:

def joined(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {choice(M.callee0(tree(xs),S.word(i)),M.callee0(tree(ys),M.callee0(tree(xs),S.word(i)))) == A.result(xs,ys,i) : S.Value}:
  %Equal.sym(S.Value,M.callee0(tree(xs),S.word(i)),A.endpoint(xs,i),called(xs,i)) :
    {choice(_,M.callee0(tree(ys),_)) == A.result(xs,ys,i) : S.Value}
  chosen(A.endpoint(xs,i),ys,shaped(1n+S.rows(xs),xs,i))

def model(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> {M.run(xs,ys,i) == A.result(xs,ys,i) : S.Value}:
  joined(xs,ys,i)

# Both calls run the same body in different scopes.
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
  G.walk(n,5n,part(C.body1(),0n),part(C.body1(),1n),part(C.body1(),2n),part(C.body1(),3n),part(C.body1(),4n))

def after(env: G.Env) -> S.Value:
  G.execute(part(C.body1(),3n),env,S.Exact{})

def hop(+env: G.Env, next: S.Value) -> S.Value:
  S.choose(G.execute(part(C.body1(),0n),env,S.Exact{}),S.seq(after(env),next),G.lookup(env,5n))

def skip(+n: Nat, +env: G.Env, p: S.Policy) ->
  {G.execute(loop(1n+n),env,p) == hop(env,G.execute(loop(n),G.Bind{5n,after(env),env},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def looped(n: Nat, +env: G.Env, +p: S.Policy) ->
  {G.execute(loop(n),env,p) == M.walk1(n,G.lookup(env,3n),G.lookup(env,4n),G.lookup(env,5n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %looped(k,G.Bind{5n,after(env),env},p) : {G.execute(loop(1n+k),env,p) == hop(env,_) : S.Value}
      skip(k,env,p)

def entry(+r: S.Value, +w: S.Value, env: G.Env) -> G.Env:
  G.Bind{5n,w,G.Bind{4n,w,G.Bind{3n,r,env}}}

# Keep the arguments abstract here. A concrete table would let the
# checker unroll the first visit in every copy of a loop result.
def scope(+a: S.Value, +b: S.Value, +w: S.Value) -> G.Env:
  G.Bind{2n,w,G.Bind{1n,b,G.Bind{0n,a,G.EmptyEnv{}}}}

def size(+r: S.Value) -> Nat:
  S.visits(S.member(r,0n))

def walked(+r: S.Value, +w: S.Value, +env: G.Env, p: S.Policy) -> S.Value:
  S.seq(r,S.seq(w,S.seq(w,G.execute(loop(size(r)),entry(r,w,env),p))))

def second(+a: S.Value, +b: S.Value, +w: S.Value, +x: S.Value, p: S.Policy) -> S.Value:
  walked(b,x,G.Bind{6n,x,scope(a,b,w)},p)

def named(+a: S.Value, +b: S.Value, +w: S.Value, p: S.Policy) ->
  {G.eval(C.tree(),scope(a,b,w),p) == choice(walked(a,w,scope(a,b,w),p),second(a,b,w,walked(a,w,scope(a,b,w),p),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def agrees(+r: S.Value, +w: S.Value, +env: G.Env, +p: S.Policy) ->
  {walked(r,w,env,p) == M.callee0(r,w) : S.Value}:
  %Equal.sym(S.Value,G.execute(loop(size(r)),entry(r,w,env),p),M.walk1(size(r),r,w,w),looped(size(r),entry(r,w,env),p)) :
    {S.seq(r,S.seq(w,S.seq(w,_))) == M.callee0(r,w) : S.Value}
  {==}

def linked(+a: S.Value, +b: S.Value, +w: S.Value, +p: S.Policy) ->
  {G.eval(C.tree(),scope(a,b,w),p) == choice(M.callee0(a,w),M.callee0(b,M.callee0(a,w))) : S.Value}:
  +x = M.callee0(a,w)
  %agrees(b,x,G.Bind{6n,x,scope(a,b,w)},p) : {G.eval(C.tree(),scope(a,b,w),p) == choice(x,_) : S.Value}
  %agrees(a,w,scope(a,b,w),p) : {G.eval(C.tree(),scope(a,b,w),p) == choice(_,second(a,b,w,_,p)) : S.Value}
  named(a,b,w,p)

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == A.result(xs,ys,i) : S.Value}:
  +x = M.callee0(tree(xs),S.word(i))
  Equal.trans(S.Value,G.eval(C.tree(),scope(tree(xs),tree(ys),S.word(i)),p),choice(x,M.callee0(tree(ys),x)),A.result(xs,ys,i),
    linked(tree(xs),tree(ys),S.word(i),p),joined(xs,ys,i))
