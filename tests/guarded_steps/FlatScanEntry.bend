import Base
import ./CodeJoin.bend as J
import ./Bits.bend as B
import ./Capture.bend as C
import ./FlatScanCached.bend as A
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as L
import ./Model.bend as M
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as H
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./TailRule.bend as K
import ./Target.bend as T
import ./Wasm.bend as W

# The source parameter and the Wasm argument use the low 64 bits.
# Both signed rejection paths leave the entire input record unchanged.
def record(xs: K.Rows(),ys: K.Rows()) -> S.Value:
  S.Good{D.record(xs,ys)}

def rejected(xs: K.Rows(),ys: K.Rows()) -> S.Value:
  X.value(xs,X.Flagged{False{},ys})

def rule(+check: K.Mode,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,out: {X.outside(i,ys) == True{} : Bool}) ->
  {X.value(xs,Z.run(check,xs,ys,i)) == rejected(xs,ys) : S.Value}:
  +old = B.high(6n,L.bits(ys,i))
  +hit = D.cached(Nat.is_ne(L.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))
  +rest = Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(K.policy(check),i)),
    X.select(ys,hit,Z.miss(check,xs,ys,i)),X.Failed{})
  %Equal.sym(Bool,X.outside(i,ys),True{},out) :
    {X.value(xs,Bool.pick(X.Reply,_,X.Flagged{False{},ys},rest)) == rejected(xs,ys) : S.Value}
  {==}

def guard(+i: Nat,ys: K.Rows()) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(H.compare(i,0n))),S.bit(Cmp.is_ge(H.compare(i,S.rows(ys)))))

def either(+a: Bool,+b: Bool) ->
  {S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

# Both front ends dispatch on this same test. Retain the suspended
# continuation for an in-range id, where the memo reader runs next.
def pick(+out: Bool,+r: S.Value,+rest: S.Value) ->
  {S.choose(S.bit(out),r,rest) == Bool.pick(S.Value,out,r,rest) : S.Value}:
  match out:
    case True{}: {==}
    case False{}: {==}

def choose(+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+rest: S.Value) ->
  {S.choose(guard(i,ys),rejected(xs,ys),rest) ==
   Bool.pick(S.Value,X.outside(i,ys),rejected(xs,ys),rest) : S.Value}:
  +r = rejected(xs,ys)
  +out = X.outside(i,ys)
  %Equal.sym(S.Value,guard(i,ys),S.bit(out),
    either(Cmp.is_lt(H.compare(i,0n)),Cmp.is_ge(H.compare(i,S.rows(ys))))) :
    {S.choose(_,r,rest) == Bool.pick(S.Value,out,r,rest) : S.Value}
  pick(out,r,rest)

def rest(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.If{_,_,body}}: body
    case _: G.Abort{}

def frame(body: G.Expr) -> G.Expr:
  G.Block{G.If{
    G.Binary{S.Or{},G.Binary{S.SignedLt{},G.Name{1n},G.Integer{0n}},
      G.Binary{S.SignedGe{},G.Name{1n},G.Length{G.Member{0n,5n}}}},
    G.Block{G.Return{G.Pair{G.Boolean{False{}},G.Name{0n}}}},body}}

def enter(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,+body: G.Expr) ->
  {G.execute(frame(body),C.inputs(xs,ys,id),p) == Bool.pick(S.Value,
    X.outside(S.bits64(id),ys),rejected(xs,ys),G.execute(body,C.inputs(xs,ys,id),p)) : S.Value}:
  match p:
    case S.Exact{}: choose(xs,ys,S.bits64(id),G.execute(body,C.inputs(xs,ys,id),S.Exact{}))
    case S.Modulo{+m}: choose(xs,ys,S.bits64(id),G.execute(body,C.inputs(xs,ys,id),S.Modulo{m}))

def source(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,p: S.Policy,text: G.Expr) -> S.Value:
  +env = C.inputs(xs,ys,id)
  G.execute(rest(G.prepare(text,env)),env,p)

def prepare(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {G.prepare(C.tree(),C.inputs(xs,ys,id)) ==
   frame(rest(G.prepare(C.tree(),C.inputs(xs,ys,id)))) : G.Expr}:
  {==}

# Check the outer constructor with the text still abstract. This
# keeps the continuation suspended until the guard admits the key.
def test(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,+text: G.Expr,
         ok: {G.prepare(text,C.inputs(xs,ys,id)) ==
              frame(rest(G.prepare(text,C.inputs(xs,ys,id)))) : G.Expr}) ->
  {G.eval(text,C.inputs(xs,ys,id),p) == Bool.pick(S.Value,
   X.outside(S.bits64(id),ys),rejected(xs,ys),source(xs,ys,id,p,text)) : S.Value}:
  +env = C.inputs(xs,ys,id)
  +tree = G.prepare(text,env)
  %Equal.sym(G.Expr,tree,frame(rest(tree)),ok) :
    {G.execute(_,env,p) == Bool.pick(S.Value,
     X.outside(S.bits64(id),ys),rejected(xs,ys),source(xs,ys,id,p,text)) : S.Value}
  enter(xs,ys,id,p,rest(tree))

def source_entry(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),p) ==
   Bool.pick(S.Value,X.outside(S.bits64(id),ys),rejected(xs,ys),source(xs,ys,id,p,C.tree())) : S.Value}:
  test(xs,ys,id,p,C.tree(),prepare(xs,ys,id))

def reject(+guard: Bool,+v: S.Value,+yes: S.Value,+no: S.Value,
           out: {guard == True{} : Bool},ok: {v == Bool.pick(S.Value,guard,yes,no) : S.Value}) ->
  {v == yes : S.Value}:
  %out : {v == Bool.pick(S.Value,_,yes,no) : S.Value}
  ok

def captured(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+p: S.Policy,
             out: {X.outside(S.bits64(id),ys) == True{} : Bool}) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),p) == rejected(xs,ys) : S.Value}:
  reject(X.outside(S.bits64(id),ys),G.eval(C.tree(),C.inputs(xs,ys,id),p),rejected(xs,ys),
    source(xs,ys,id,p,C.tree()),out,source_entry(xs,ys,id,p))

# Name the in-bounds continuation of the generated model. These calls
# stay suspended behind the guard, including the recursive size query.
def field(r: S.Value,t: Nat,i: S.Value,k: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,t),S.apply(~S.pair,i,S.word(k)))

def size(+r: S.Value,+i: S.Value) -> S.Value:
  S.choose(S.binary(S.Eq{},S.Exact{},field(r,5n,i,0n),S.word(8n)),
    S.chain(M.callee1(r,i),+v => S.bind(S.second(v),+s =>
      S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},S.first(v),S.word(1n)),s))),
    S.apply(~S.pair,S.bit(False{}),r))

def walk(r: S.Value,+s: S.Value,+i: S.Value) -> S.Value:
  S.bind(field(s,4n,field(s,5n,i,3n),4n),+j =>
    S.bind(S.bit(False{}),+b => S.bind(S.bit(True{}),+ok =>
      M.walk0(S.visits(S.member(r,4n)),s,i,S.apply(~S.pair,j,S.apply(~S.pair,b,ok))))))

def save(i: S.Value,pair: S.Value) -> S.Value:
  S.chain(pair,+v => S.bind(S.second(v),+s => S.bind(S.first(v),+b =>
    S.chain(M.callee6(s,i,S.word(6n),b),+next => S.apply(~S.pair,b,next)))))

def miss(+r: S.Value,+i: S.Value) -> S.Value:
  S.bind(S.bit(False{}),+b => S.chain(size(r,i),+pair => S.bind(S.second(pair),+s =>
    save(i,S.choose(S.first(pair),walk(r,s,i),S.apply(~S.pair,b,s))))))

def read(+r: S.Value,+i: S.Value) -> S.Value:
  S.bind(M.callee0(r,i,S.word(6n)),+h => S.choose(S.binary(S.Ne{},S.Exact{},h,S.word(0n)),
    S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},h,S.word(2n)),r),miss(r,i)))

def model_entry(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {M.run(xs,ys,id) == Bool.pick(S.Value,X.outside(S.bits64(id),ys),rejected(xs,ys),
    read(record(xs,ys),S.word64(id))) : S.Value}:
  choose(xs,ys,S.bits64(id),read(record(xs,ys),S.word64(id)))

def lowered(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,out: {X.outside(S.bits64(id),ys) == True{} : Bool}) ->
  {M.run(xs,ys,id) == rejected(xs,ys) : S.Value}:
  reject(X.outside(S.bits64(id),ys),M.run(xs,ys,id),rejected(xs,ys),
    read(record(xs,ys),S.word64(id)),out,model_entry(xs,ys,id))

def agrees(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+out: {X.outside(S.bits64(id),ys) == True{} : Bool}) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +source = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  Equal.trans(S.Value,M.run(xs,ys,id),rejected(xs,ys),source,lowered(xs,ys,id,out),
    Equal.sym(S.Value,source,rejected(xs,ys),captured(xs,ys,id,S.Exact{},out)))

def params(+a: R.ABI,xs: K.Rows(),ys: K.Rows(),id: Nat) -> W.Locals:
  T.inputs(xs,ys,id,R.addr(a,0n),R.addr(a,1n),R.addr(a,2n),R.addr(a,3n),R.addr(a,4n))

def attach(xs: K.Rows(),ys: K.Rows(),code: W.Code,+target: W.Immediate,ids: List<&2,W.Immediate>,child: W.Code) -> W.Code:
  +visits : Nat = 1n+S.rows(xs)
  caller = W.assisted(W.layered(code,[target],ids,1n+S.rows(ys),visits),target,child)
  W.budgeted(caller,visits,0n,[])

def link(xs: K.Rows(),ys: K.Rows(),child: W.Code) -> W.Code:
  attach(xs,ys,T.code(),T.target2816(),T.queries(),child)

def bound(+ls: W.Locals) -> W.Locals:
  W.SetAt{5n,A.header(W.get(ls,0n)),ls}

def stop(ls: W.Locals,ys: K.Rows()) -> W.Flow:
  W.Jump{1n,W.SetAt{2n,W.Flag{False{}},ls},R.state(ys)}

def route(+ls: W.Locals,+ys: K.Rows(),negative: Bool,large: Bool) -> W.Flow:
  Bool.pick(W.Flow,negative,stop(ls,ys),
    Bool.pick(W.Flow,Bool.not(large),W.Jump{0n,bound(ls),R.state(ys)},stop(bound(ls),ys)))

def check_bound(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,+child: W.Code) ->
  {F.path(W.limited(A.first(link(xs,ys,child)),R.start(params(a,xs,ys,id),ys),m,1n+S.rows(xs))) ==
   route(params(a,xs,ys,id),ys,Cmp.is_lt(H.compare(S.bits64(id),0n)),Cmp.is_ge(H.compare(S.bits64(id),S.rows(ys)))) : W.Flow}:
  {==}

# Negative ids skip the header load. The other exit keeps the header
# in local 5 until the caller returns. Valid inputs reach the memo read.
def path(+ls: W.Locals,+ys: K.Rows(),+negative: Bool,+large: Bool) ->
  {route(ls,ys,negative,large) == F.path(route(ls,ys,negative,large)) : W.Flow}:
  match negative large:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def after(+m: Nat,+visits: Nat,b: W.Code,z: W.Code,f: W.Flow) -> W.Flow:
  W.limited(z,W.leave(W.limited(b,W.leave(f),m,visits)),m,visits)

# The bounds test can branch out of one or both enclosing blocks.
# Transport its path through both exits before dropping private locals.
def leave(+m: Nat,+visits: Nat,+a: W.Code,+b: W.Code,+z: W.Code,+ls: W.Locals,+ys: K.Rows(),+y: W.Flow,
          ok: {F.path(W.limited(a,R.start(ls,ys),m,visits)) == F.path(y) : W.Flow}) ->
  {R.finish(W.limited(W.Block{W.Block{a,b},z},R.start(ls,ys),m,visits)) ==
   R.finish(after(m,visits,b,z,y)) : W.Flow}:
  +x = W.limited(a,R.start(ls,ys),m,visits)
  +left = W.limited(b,W.leave(x),m,visits)
  +right = W.limited(b,W.leave(y),m,visits)
  +done = after(m,visits,b,z,y)
  R.use(after(m,visits,b,z,x),done,R.finish(done),
    A.keep(m,visits,z,left,right,A.keep(m,visits,b,x,y,ok)),{==})

def resume(+xs: K.Rows(),+ys: K.Rows(),ls: W.Locals,+m: Nat,+c: W.Code) -> S.Value:
  +n : Nat = 1n+S.rows(xs)
  +body = W.limited(A.second(c),R.start(bound(ls),ys),m,n)
  W.revision_result(W.limited(A.last(c),W.leave(body),m,n),5n,record(xs,ys))

# A failed bounds test jumps over the complete second block. Only the
# final get runs, regardless of the unselected field and query code.
def last() -> W.Code:
  W.Step{W.Get{2n},W.End{}}

def stopped(+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+c: W.Code,
            end: {A.last(c) == last() : W.Code}) ->
  {R.observe(R.finish(after(m,1n+S.rows(xs),A.second(c),A.last(c),stop(ls,ys))),5n,record(xs,ys)) ==
   rejected(xs,ys) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +out = rejected(xs,ys)
  +r = record(xs,ys)
  +z : W.Locals = W.SetAt{2n,W.Flag{False{}},ls}
  %Equal.sym(W.Code,A.last(c),last(),end) :
    {R.observe(R.finish(after(m,n,A.second(c),_,stop(ls,ys))),5n,r) == out : S.Value}
  %J.jump_at(A.second(c),m,0n,z,R.state(ys),n) :
    {R.observe(R.finish(W.limited(last(),W.leave(_),m,n)),5n,r) == out : S.Value}
  {==}

def exits(+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+c: W.Code,+negative: Bool,+large: Bool,
          end: {A.last(c) == last() : W.Code}) ->
  {R.observe(R.finish(after(m,1n+S.rows(xs),A.second(c),A.last(c),route(ls,ys,negative,large))),5n,record(xs,ys)) ==
   Bool.pick(S.Value,Bool.or(negative,large),rejected(xs,ys),resume(xs,ys,ls,m,c)) : S.Value}:
  match negative large:
    case True{} _: stopped(xs,ys,ls,m,c,end)
    case False{} True{}: stopped(xs,ys,bound(ls),m,c,end)
    case False{} False{}:
      +n : Nat = 1n+S.rows(xs)
      +f = after(m,n,A.second(c),A.last(c),W.Jump{0n,bound(ls),R.state(ys)})
      +r = record(xs,ys)
      Equal.sym(S.Value,W.revision_result(f,5n,r),R.observe(R.finish(f),5n,r),R.result(f,5n,r))

def blocks(+c: W.Code) -> W.Code:
  W.Block{W.Block{A.first(c),A.second(c)},A.last(c)}

# Keep the observed execution and its suspended continuation together.
# Converting either term in isolation would expand the entire scan.
def Choice(+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+code: W.Code,+next: W.Code,out: Bool) -> Type:
  {W.revision_result(W.limited(code,R.start(ls,ys),m,1n+S.rows(xs)),5n,record(xs,ys)) ==
   Bool.pick(S.Value,out,rejected(xs,ys),resume(xs,ys,ls,m,next)) : S.Value}

def select(+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+c: W.Code,+negative: Bool,+large: Bool,+out: Bool,
           same: {Bool.or(negative,large) == out : Bool},
           shape: {c == blocks(c) : W.Code},end: {A.last(c) == last() : W.Code},
           ok: {F.path(W.limited(A.first(c),R.start(ls,ys),m,1n+S.rows(xs))) ==
                route(ls,ys,negative,large) : W.Flow}) ->
  Choice(xs,ys,ls,m,c,c,out):
  +n : Nat = 1n+S.rows(xs)
  +x = W.limited(A.first(c),R.start(ls,ys),m,n)
  +y = route(ls,ys,negative,large)
  +f = W.limited(c,R.start(ls,ys),m,n)
  +g = after(m,n,A.second(c),A.last(c),y)
  +r = record(xs,ys)
  +result = Bool.pick(S.Value,Bool.or(negative,large),rejected(xs,ys),resume(xs,ys,ls,m,c))
  %same : {W.revision_result(f,5n,r) == Bool.pick(S.Value,_,rejected(xs,ys),resume(xs,ys,ls,m,c)) : S.Value}
  %Equal.sym(S.Value,W.revision_result(f,5n,r),R.observe(R.finish(f),5n,r),R.result(f,5n,r)) :
    {_ == result : S.Value}
  %Equal.sym(W.Code,c,blocks(c),shape) :
    {R.observe(R.finish(W.limited(_,R.start(ls,ys),m,n)),5n,r) == result : S.Value}
  %Equal.sym(W.Flow,R.finish(W.limited(blocks(c),R.start(ls,ys),m,n)),R.finish(g),
    leave(m,n,A.first(c),A.second(c),A.last(c),ls,ys,y,
      Equal.trans(W.Flow,F.path(x),y,F.path(y),ok,path(ls,ys,negative,large)))) :
    {R.observe(_,5n,r) == result : S.Value}
  exits(xs,ys,ls,m,c,negative,large,end)

def selected(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,+child: W.Code) ->
  Choice(xs,ys,params(a,xs,ys,id),m,link(xs,ys,child),link(xs,ys,child),X.outside(S.bits64(id),ys)):
  select(xs,ys,params(a,xs,ys,id),m,link(xs,ys,child),Cmp.is_lt(H.compare(S.bits64(id),0n)),
    Cmp.is_ge(H.compare(S.bits64(id),S.rows(ys))),X.outside(S.bits64(id),ys),{==},
    {==},{==},check_bound(a,xs,ys,id,m,child))

# Expand the runner once, before instantiating the two recursive bodies.
# This keeps the entry proof independent of the depth of either callee.
def pair(xs: K.Rows(),ys: K.Rows(),+target: W.Immediate,helper: W.Immediate,
         query: W.Code,other: W.Code,+ids: List<&2,W.Immediate>) -> W.Code:
  +depth : Nat = 1n+S.rows(ys)
  +visits : Nat = 1n+S.rows(xs)
  W.descend_pair(depth,visits,target,helper,
    W.layered(other,[target],ids,depth,visits),W.layered(query,[target],ids,depth,visits))

def enter_scan(+xs: K.Rows(),+ys: K.Rows(),+code: W.Code,+ls: W.Locals,+m: Nat,
               +target: W.Immediate,+helper: W.Immediate,+query: W.Code,+other: W.Code,+ids: List<&2,W.Immediate>,
               +value: S.Value,ok: {W.revision_result(W.limited(
                 attach(xs,ys,code,target,ids,pair(xs,ys,target,helper,query,other,ids)),
                 R.start(ls,ys),m,1n+S.rows(xs)),5n,record(xs,ys)) == value : S.Value}) ->
  {W.enter_scan(code,ls,m,target,helper,query,other,ids,ys,5n,record(xs,ys),xs) == value : S.Value}:
  ok

def adapt(+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+code: W.Code,+next: W.Code,+out: Bool,
          shape: {code == next : W.Code},ok: Choice(xs,ys,ls,m,next,next,out)) ->
  Choice(xs,ys,ls,m,code,next,out):
  %Equal.sym(W.Code,code,next,shape) : Choice(xs,ys,ls,m,_,next,out)
  ok

def attached(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,+child: W.Code) ->
  Choice(xs,ys,params(a,xs,ys,id),m,attach(xs,ys,T.code(),T.target2816(),T.queries(),child),
    link(xs,ys,child),X.outside(S.bits64(id),ys)):
  adapt(xs,ys,params(a,xs,ys,id),m,attach(xs,ys,T.code(),T.target2816(),T.queries(),child),
    link(xs,ys,child),X.outside(S.bits64(id),ys),{==},selected(a,xs,ys,id,m,child))

def around(+xs: K.Rows(),+ys: K.Rows(),+code: W.Code,+ls: W.Locals,+m: Nat,
           +target: W.Immediate,+helper: W.Immediate,+query: W.Code,+other: W.Code,+ids: List<&2,W.Immediate>,
           +next: W.Code,+out: Bool,ok: Choice(xs,ys,ls,m,attach(xs,ys,code,target,ids,
             pair(xs,ys,target,helper,query,other,ids)),next,out)) ->
  {W.enter_scan(code,ls,m,target,helper,query,other,ids,ys,5n,record(xs,ys),xs) ==
   Bool.pick(S.Value,out,rejected(xs,ys),resume(xs,ys,ls,m,next)) : S.Value}:
  enter_scan(xs,ys,code,ls,m,target,helper,query,other,ids,
    Bool.pick(S.Value,out,rejected(xs,ys),resume(xs,ys,ls,m,next)),ok)

def wasm_entry(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat) ->
  {W.enter_scan(T.code(),params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,record(xs,ys),xs) ==
   Bool.pick(S.Value,X.outside(S.bits64(id),ys),rejected(xs,ys),resume(xs,ys,params(a,xs,ys,id),m,
      link(xs,ys,pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries())))) : S.Value}:
  +child = pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries())
  around(xs,ys,T.code(),params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),link(xs,ys,child),X.outside(S.bits64(id),ys),attached(a,xs,ys,id,m,child))

def linked(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,
           out: {X.outside(S.bits64(id),ys) == True{} : Bool}) ->
  {W.enter_scan(T.code(),params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,record(xs,ys),xs) == rejected(xs,ys) : S.Value}:
  +v = W.enter_scan(T.code(),params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,record(xs,ys),xs)
  +child = pair(xs,ys,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),T.queries())
  reject(X.outside(S.bits64(id),ys),v,rejected(xs,ys),resume(xs,ys,params(a,xs,ys,id),m,
    link(xs,ys,child)),out,wasm_entry(a,xs,ys,id,m))

def compiled(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+m: Nat,
             +out: {X.outside(S.bits64(id),ys) == True{} : Bool}) ->
  {W.enter_scan(T.code(),params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,record(xs,ys),xs) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m}) : S.Value}:
  +value = W.enter_scan(T.code(),params(a,xs,ys,id),m,T.target2816(),T.helper(),T.callee2816(),T.callee2817(),
    T.queries(),ys,5n,record(xs,ys),xs)
  +source = G.eval(C.tree(),C.inputs(xs,ys,id),S.Modulo{m})
  Equal.trans(S.Value,value,rejected(xs,ys),source,linked(a,xs,ys,id,m,out),
    Equal.sym(S.Value,source,rejected(xs,ys),captured(xs,ys,id,S.Modulo{m},out)))
