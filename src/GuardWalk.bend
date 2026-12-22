import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./GuardProjection.bend as V
import ./GuardCache.bend as K
import ./GuardMove.bend as A
import ./GuardRule.bend as R
import ./ImageRule.bend as I
import ./LinkedGuard.bend as L
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizePlan.bend as P

def value(v: Maybe<&2,Bool>) -> S.Value:
  K.value(v)

def state(j: Nat,a: Bool,b: Bool,ok: Bool) -> S.Value:
  A.state(j,a,b,ok)

def code(n: Nat) -> G.Expr:
  G.walk(n,V.tmp(),V.scan_test(),V.stop(),V.found(),V.scan_step(),V.finish())

def scope(env: G.Env,j: Nat,a: Bool,b: Bool) -> G.Env:
  G.Bind{V.tmp(),state(j,a,b,True{}),env}

# The IR extractor carries the transition result once. The independent
# source scan uses its pure test for stop, then reads the corresponding
# tuple on the selected branch. Both paths enter the same tail state.
def actual(source: Bool,n: Nat,p: S.Policy,+env: G.Env,j: Nat,a: Bool,b: Bool) -> S.Value:
  match source:
    case False{}: N.scan_walk(n,G.lookup(env,N.slot(0n)),G.lookup(env,N.slot(1n)),state(j,a,b,True{}))
    case True{}: G.execute(code(n),scope(env,j,a,b),p)

def execute(source: Bool,n: Nat,+p: S.Policy,+env: G.Env,+v: S.Value) -> S.Value:
  match source:
    case False{}:
      +r = G.lookup(env,N.slot(0n))
      +i = G.lookup(env,N.slot(1n))
      S.bind(v,+next => S.choose(S.first(next),N.scan_walk(n,r,i,S.second(next)),N.scan_done(r,i,S.second(next))))
    case True{}:
      S.choose(S.invert(S.first(v)),
        S.bind(S.second(v),+next => G.execute(V.finish(),G.Bind{V.tmp(),next,env},p)),
        S.bind(S.second(v),+next => G.execute(code(n),G.Bind{V.tmp(),next,env},p)))

def step(+r: S.Value,+i: S.Value,+j: Nat,+a: Bool,+b: Bool) -> S.Value:
  N.scan_move(r,i,S.word(j),S.bit(a),S.bit(b),S.bit(True{}))

def moved(+env: G.Env,+j: Nat,+a: Bool,+b: Bool,+p: S.Policy) ->
  {G.execute(V.scan_move(),scope(env,j,a,b),p) == step(G.lookup(env,N.slot(0n)),G.lookup(env,N.slot(1n)),j,a,b) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def test(j: Nat) -> Bool:
  Cmp.is_ge(Z.compare32(j,0n))

def done(a: Bool,b: Bool) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b))

def result(+source: Bool,+n: Nat,+p: S.Policy,+env: G.Env,+j: Nat,+a: Bool,+b: Bool,v: S.Value) -> S.Value:
  S.choose(S.bit(test(j)),execute(source,n,p,scope(env,j,a,b),v),done(a,b))

def unroll(+n: Nat,+p: S.Policy,+env: G.Env,+j: Nat,+a: Bool,+b: Bool) ->
  {actual(True{},1n+n,p,env,j,a,b) == result(True{},n,p,env,j,a,b,G.execute(V.scan_move(),scope(env,j,a,b),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def expand(+source: Bool,+n: Nat,+p: S.Policy,+env: G.Env,+j: Nat,+a: Bool,+b: Bool) ->
  {actual(source,1n+n,p,env,j,a,b) ==
   result(source,n,p,env,j,a,b,step(G.lookup(env,N.slot(0n)),G.lookup(env,N.slot(1n)),j,a,b)) : S.Value}:
  match source:
    case False{}: {==}
    case True{}:
      %moved(env,j,a,b,p) :
        {actual(True{},1n+n,p,env,j,a,b) == result(True{},n,p,env,j,a,b,_) : S.Value}
      unroll(n,p,env,j,a,b)

def open_row(+source: Bool,+n: Nat,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
             +ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+a: Bool,+b: Bool,
             owner: {G.lookup(env,N.slot(0n)) == P.input(xs,ys) : S.Value},key: {G.lookup(env,N.slot(1n)) == S.word(i) : S.Value}) ->
  {actual(source,1n+n,p,env,j,a,b) == result(source,n,p,env,j,a,b,
    A.result(ys,S.row_at(xs,S.link(True{},j)),i,a,b,Nat.is_lt(S.link(True{},j),S.rows(xs)))) : S.Value}:
  +v = actual(source,1n+n,p,env,j,a,b)
  %A.move(xs,ys,i,j,a,b) : {v == result(source,n,p,env,j,a,b,_) : S.Value}
  %key : {v == result(source,n,p,env,j,a,b,step(P.input(xs,ys),_,j,a,b)) : S.Value}
  %owner : {v == result(source,n,p,env,j,a,b,step(_,G.lookup(env,N.slot(1n)),j,a,b)) : S.Value}
  expand(source,n,p,env,j,a,b)

def Rest(+source: Bool,+n: Nat,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+i: Nat) -> Type:
  @+j: Nat -> @+a: Bool -> @+b: Bool ->
    {actual(source,n,p,env,j,a,b) == value(R.walk(n,xs,ys,i,S.link(True{},j),a,b)) : S.Value}

def resumed(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,j: Nat,op: R.Action) -> Maybe<&2,Bool>:
  R.resume(op,S.link(True{},j),+k => +x => +y => R.walk(n,xs,ys,i,k,x,y))

def resume(+source: Bool,+n: Nat,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+a: Bool,+b: Bool,+next: Nat,+op: R.Action,+inside: Bool,
           ih: Rest(source,n,p,env,xs,ys,i)) ->
  {execute(source,n,p,env,S.within(inside,A.reply(next,a,b,op))) ==
   value(I.pick(inside,resumed(n,xs,ys,i,next,op),None{})) : S.Value}:
  match source op inside:
    case False{} _ False{}: {==}
    case True{} _ False{}: {==}
    case False{} R.Faulted{} True{}: {==}
    case True{} R.Faulted{} True{}: {==}
    case False{} R.Break{} True{}: {==}
    case True{} R.Break{} True{}: {==}
    case False{} R.Advance{+x,+y} True{}: ih(next,x,y)
    case True{} R.Advance{+x,+y} True{}: ih(next,x,y)

def branch(+yes: Bool,+a: Bool,+b: Bool,+v: Maybe<&2,Bool>,+work: S.Value,same: {work == value(v) : S.Value}) ->
  {S.choose(S.bit(yes),work,done(a,b)) == value(I.pick(yes,v,Some{Bool.and(a,b)})) : S.Value}:
  match yes a:
    case True{} _: same
    case False{} True{}: {==}
    case False{} False{}: {==}

def advance(+source: Bool,+n: Nat,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+j: Nat,+a: Bool,+b: Bool,ih: Rest(source,n,p,scope(env,j,a,b),xs,ys,i)) ->
  {result(source,n,p,env,j,a,b,A.result(ys,S.row_at(xs,S.link(True{},j)),i,a,b,Nat.is_lt(S.link(True{},j),S.rows(xs)))) ==
   value(R.walk(1n+n,xs,ys,i,S.link(True{},j),a,b)) : S.Value}:
  +k = S.link(True{},j)
  +row = S.row_at(xs,k)
  +next = S.cell(row,6n)
  +op = R.visit(ys,row,i,a,b)
  +ok = Nat.is_lt(k,S.rows(xs))
  +v = I.pick(ok,resumed(n,xs,ys,i,next,op),None{})
  +e = scope(env,j,a,b)
  +work = execute(source,n,p,e,A.result(ys,row,i,a,b,ok))
  %L.zero(j) : {S.choose(S.bit(test(j)),work,done(a,b)) == value(I.pick(Cmp.is_ge(_),v,Some{Bool.and(a,b)})) : S.Value}
  branch(test(j),a,b,v,work,resume(source,n,p,e,xs,ys,i,a,b,next,op,ok,ih))

def induction(+n: Nat,+source: Bool,+p: S.Policy,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
              +ys: List<&2,List<&2,Nat>>,+i: Nat,+owner: {G.lookup(env,N.slot(0n)) == P.input(xs,ys) : S.Value},
              +key: {G.lookup(env,N.slot(1n)) == S.word(i) : S.Value}) -> Rest(source,n,p,env,xs,ys,i):
  match n source:
    case 0n False{}: +j => +a => +b => {==}
    case 0n True{}: +j => +a => +b => {==}
    case 1n++m +mode:
      +j => +a => +b =>
        +k = S.link(True{},j)
        +u = A.result(ys,S.row_at(xs,k),i,a,b,Nat.is_lt(k,S.rows(xs)))
        Equal.trans(S.Value,actual(mode,1n+m,p,env,j,a,b),result(mode,m,p,env,j,a,b,u),
          value(R.walk(1n+m,xs,ys,i,k,a,b)),open_row(mode,m,p,env,xs,ys,i,j,a,b,owner,key),
          advance(mode,m,p,env,xs,ys,i,j,a,b,induction(m,mode,p,scope(env,j,a,b),xs,ys,i,owner,key)))

def walk(+n: Nat,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
         +a: Bool,+b: Bool,+env: G.Env,owner: {G.lookup(env,N.slot(0n)) == P.input(xs,ys) : S.Value},
         key: {G.lookup(env,N.slot(1n)) == S.word(i) : S.Value}) ->
  {G.execute(code(n),scope(env,j,a,b),p) == value(R.walk(n,xs,ys,i,S.link(True{},j),a,b)) : S.Value}:
  induction(n,True{},p,env,xs,ys,i,owner,key)(j,a,b)

def model(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+a: Bool,+b: Bool) ->
  {N.scan_walk(n,P.input(xs,ys),S.word(i),state(j,a,b,True{})) == value(R.walk(n,xs,ys,i,S.link(True{},j),a,b)) : S.Value}:
  +env : G.Env = G.Bind{N.slot(1n),S.word(i),G.Bind{N.slot(0n),P.input(xs,ys),G.EmptyEnv{}}}
  induction(n,False{},S.Exact{},env,xs,ys,i,{==},{==})(j,a,b)
