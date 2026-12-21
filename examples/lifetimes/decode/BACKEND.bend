import Base
import ./Bits.bend as B
import ./Wasm.bend as W
import ./CodeSplit.bend as P
import ./Target.bend as T
import ./FormalSymbol.bend as F
import ./Capture.bend as C
import ./SymbolThreshold.bend as H
import ./Refine.bend as R
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./FormalSource.bend as U
import ./FormalCount.bend as A

def pair(i: Nat,j: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{i},S.Word{j}}}

def in_range(+c: Cmp,v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(c)),S.Fault{},S.choose(S.bit(Cmp.is_lt(c)),v,S.Fault{}))

def fetch(c: Cmp,x: Nat) -> S.Value:
  S.widen32(S.within(Cmp.is_lt(c),S.word(x)))

def seed(+c: Cmp,+i: Nat,+x: Nat,f: @+v:S.Value -> S.Value) ->
  {S.bind(S.apply(~S.pair,S.word(i),fetch(c,x)),f) ==
   in_range(c,f(pair(i,S.link(True{},x)))) : S.Value}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def branch(+s: Cmp,+c: Cmp,+i: Nat,+x: Nat,+z: Nat,f: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(Cmp.is_lt(s)),S.bind(S.apply(~S.pair,S.word(i),fetch(c,x)),f),fetch(c,z)) ==
   S.choose(S.bit(Cmp.is_ge(s)),in_range(c,S.word(S.link(True{},z))),in_range(c,f(pair(i,S.link(True{},x))))) : S.Value}:
  match s c:
    case LT{} t: seed(t,i,x,f)
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def cell(tab: S.Value,j: Nat,col: Nat) -> S.Value:
  S.widen32(S.apply(~S.column,tab,pair(j,col)))

def turn(+tab: S.Value,bound: S.Value,+i: Nat,+j: Nat,f: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},S.word(i),bound),
    S.bind(S.apply(~S.pair,S.word(S.sum(64n,i,1n)),cell(tab,j,6n)),f),cell(tab,j,11n))

def reads(+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,f: @+v:S.Value -> S.Value) ->
  {turn(S.table(xs),S.word(n),i,j,f) ==
   A.round(xs,n,i,j,f(pair(S.sum(64n,i,1n),A.read(xs,j,6n)))) : S.Value}:
  branch(Z.compare(i,n),Nat.cmp(j,S.rows(xs)),S.sum(64n,i,1n),S.cell(S.row_at(xs,j),6n),S.cell(S.row_at(xs,j),11n),f)

def one(+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,+env: G.Env,f: @+v:S.Value -> S.Value,
    tab: {U.rows(env) == S.table(xs) : S.Value}, bound: {G.lookup(env,4n) == S.word(n) : S.Value}) ->
  {turn(U.rows(env),G.lookup(env,4n),i,j,f) ==
   A.round(xs,n,i,j,f(pair(S.sum(64n,i,1n),A.read(xs,j,6n)))) : S.Value}:
  %Equal.sym(S.Value,U.rows(env),S.table(xs),tab) :
    {turn(_,G.lookup(env,4n),i,j,f) == A.round(xs,n,i,j,f(pair(S.sum(64n,i,1n),A.read(xs,j,6n)))) : S.Value}
  %Equal.sym(S.Value,G.lookup(env,4n),S.word(n),bound) :
    {turn(S.table(xs),_,i,j,f) == A.round(xs,n,i,j,f(pair(S.sum(64n,i,1n),A.read(xs,j,6n)))) : S.Value}
  reads(xs,n,i,j,f)

def eval(k: Nat,env: G.Env,state: S.Value,m: Nat) -> S.Value:
  G.execute(U.loop(k),G.Bind{7n,state,env},S.Modulo{m})

# Each source step shadows only the private pair. The next test reads
# the same count and immutable table, including on a repeated cursor.
def linked(r: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,+env: G.Env,+m: Nat,
    +tab: {U.rows(env) == S.table(xs) : S.Value}, +bound: {G.lookup(env,4n) == S.word(n) : S.Value}) ->
  {eval(r,env,pair(i,j),m) == A.trace(r,xs,n,i,j) : S.Value}:
  match r:
    case 0n: {==}
    case 1n+ +k:
      +next : G.Env = G.Bind{7n,pair(i,j),env}
      %linked(k,xs,n,S.sum(64n,i,1n),A.read(xs,j,6n),next,m,tab,bound) :
        {eval(1n+k,env,pair(i,j),m) == A.round(xs,n,i,j,_) : S.Value}
      one(xs,n,i,j,env,+v => eval(k,next,v,m),tab,bound)

def path(+xs: List<&2,List<&2,Nat>>,+n: Nat,+f: Nat,+env: G.Env,+m: Nat,
    tab: {U.rows(env) == S.table(xs) : S.Value}, bound: {G.lookup(env,4n) == S.word(n) : S.Value}) ->
  {S.bind(U.seed(xs,f),+v => eval(1n+S.rows(xs),env,v,m)) ==
   A.inside(f,S.rows(xs),A.trace(1n+S.rows(xs),xs,n,0n,A.read(xs,f,4n))) : S.Value}:
  %linked(1n+S.rows(xs),xs,n,0n,A.read(xs,f,4n),env,m,tab,bound) :
    {S.bind(U.seed(xs,f),+v => eval(1n+S.rows(xs),env,v,m)) == A.inside(f,S.rows(xs),_) : S.Value}
  seed(Nat.cmp(f,S.rows(xs)),0n,S.cell(S.row_at(xs,f),4n),+v => eval(1n+S.rows(xs),env,v,m))

def formal(+xs: List<&2,List<&2,Nat>>,+n: Nat,+s: Nat,+f: Nat,+e: Nat,+m: Nat) -> S.Value:
  +env : G.Env = G.Bind{4n,S.word(n),U.supplied(xs,s,f,e)}
  S.bind(U.seed(xs,f),+v => eval(1n+S.rows(xs),env,v,m))

def hop(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+n: Nat,+s: Nat,+f: Nat,+e: Nat,+m: Nat) ->
  {A.formal(1n+S.rows(xs),xs,p,d,h,n,f,s,e,m) == formal(xs,n,s,f,e,m) : S.Value}:
  %Equal.sym(S.Value,formal(xs,n,s,f,e,m),A.inside(f,S.rows(xs),A.trace(1n+S.rows(xs),xs,n,0n,A.read(xs,f,4n))),
    path(xs,n,f,G.Bind{4n,S.word(n),U.supplied(xs,s,f,e)},m,{==},{==})) :
    {A.formal(1n+S.rows(xs),xs,p,d,h,n,f,s,e,m) == _ : S.Value}
  A.execute(xs,p,d,h,n,f,s,e,m)

# Leave the low payload digit open until the exact code and source
# literal have been checked. Both occurrences are in the original body.
def splice(+y: Nat) -> W.Code:
  P.take(1n,F.guard(),W.Step{W.Magnitude64{A.digits(y)},
    P.take(2n,P.after(2n,F.guard()),W.Step{W.Magnitude64{A.digits(y)},P.after(5n,F.guard())})})

def decoder(y: Nat) -> W.Code:
  P.swap(2n,T.code(),P.swap(1n,P.block(2n,T.code()),splice(y)))

def exact() -> {T.code() == decoder(64n) : W.Code}:
  {==}

def arms(+s: Nat,+e: Nat,q: Nat,v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(e,0n))),
    S.choose(S.bit(Cmp.is_gt(Z.compare(e,q))),
      S.word(S.sum(64n,s,S.bound_result(S.Minus{},64n,True{},0n,e))),v),S.word(e))

def raw(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+y: Nat,+s: Nat,+f: Nat,+e: Nat,+m: Nat) ->
  {W.walk(decoder(y),F.inputs(xs,p,h,d,s,f,e),m,xs) ==
   arms(s,e,A.threshold(y),A.formal(1n+S.rows(xs),xs,p,d,h,S.difference(64n,A.threshold(y),e),f,s,e,m)) : S.Value}:
  {==}

def wasm(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+y: Nat,+s: Nat,+f: Nat,+e: Nat,+m: Nat) ->
  {W.walk(decoder(y),F.inputs(xs,p,h,d,s,f,e),m,xs) ==
   arms(s,e,A.threshold(y),formal(xs,S.difference(64n,A.threshold(y),e),s,f,e,m)) : S.Value}:
  %hop(xs,p,d,h,S.difference(64n,A.threshold(y),e),s,f,e,m) :
    {W.walk(decoder(y),F.inputs(xs,p,h,d,s,f,e),m,xs) == arms(s,e,A.threshold(y),_) : S.Value}
  raw(xs,p,d,h,y,s,f,e,m)

# The emitted branches test the complements of the two source guards.
def conditions(+a: Cmp,+b: Cmp,+direct: S.Value,+local: S.Value,+link: S.Value) ->
  {S.choose(S.bit(Cmp.is_lt(a)),S.choose(S.bit(Cmp.is_gt(b)),local,link),direct) ==
   S.choose(S.bit(Cmp.is_ge(a)),direct,S.choose(S.bit(Cmp.is_le(b)),link,local)) : S.Value}:
  match a b:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def choice(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+m: Nat,+q: S.Value) -> S.Value:
  +n = S.calculate(S.Minus{},False{},S.Modulo{m},q,S.word(e))
  +env : G.Env = G.Bind{4n,n,U.supplied(xs,s,f,e)}
  S.choose(S.binary(S.SignedGe{},S.Modulo{m},S.word(e),S.word(0n)),S.word(e),
    S.choose(S.binary(S.SignedLe{},S.Modulo{m},S.word(e),q),
      S.seq(n,S.bind(U.seed(xs,f),+v => eval(1n+S.rows(xs),env,v,m))),
      S.calculate(S.Plus{},False{},S.Modulo{m},S.word(s),
        S.calculate(S.Minus{},False{},S.Modulo{m},S.boundary(True{},0n),S.word(e)))))

def constant(+g: List<&2,Nat>,+q: Nat,+m: Nat,neg: {U.minus(g) == S.word(q) : S.Value}) ->
  {S.calculate(S.Minus{},False{},S.Modulo{m},S.word(0n),S.magnitude(g)) == S.word(q) : S.Value}:
  R.returned(G.Compute{S.Minus{},False{},G.Integer{0n},G.Magnitude{g}},G.EmptyEnv{},m,S.Word{q},neg)

def source(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+m: Nat,+g: List<&2,Nat>,+q: Nat,
           neg: {U.minus(g) == S.word(q) : S.Value}) ->
  {arms(s,e,q,formal(xs,S.difference(64n,q,e),s,f,e,m)) ==
   G.eval(U.quote(g),U.supplied(xs,s,f,e),S.Modulo{m}) : S.Value}:
  %Equal.sym(S.Value,S.calculate(S.Minus{},False{},S.Modulo{m},S.word(0n),S.magnitude(g)),S.word(q),constant(g,q,m,neg)) :
    {arms(s,e,q,formal(xs,S.difference(64n,q,e),s,f,e,m)) == choice(xs,s,f,e,m,_) : S.Value}
  conditions(Z.compare(e,0n),Z.compare(e,q),S.word(e),
    S.word(S.sum(64n,s,S.bound_result(S.Minus{},64n,True{},0n,e))),formal(xs,S.difference(64n,q,e),s,f,e,m))

def inputs(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+s: Nat,+f: Nat,+e: Nat) ->
  {T.inputs(xs,s,f,e,p,d,h) == F.inputs(xs,p,h,d,S.bits64(s),S.bits64(f),S.bits64(e)) : W.Locals}:
  {==}

def code(+xs: List<&2,List<&2,Nat>>,+p: Nat,+d: Nat,+h: Nat,+y: Nat,+s: Nat,+f: Nat,+e: Nat,+m: Nat,
    +g: List<&2,Nat>,comp: {T.code() == decoder(y) : W.Code}, cap: {C.tree() == U.quote(g) : G.Expr},
    neg: {U.minus(g) == S.word(A.threshold(y)) : S.Value}) ->
  {W.walk(T.code(),T.inputs(xs,s,f,e,p,d,h),m,xs) == G.eval(C.tree(),C.inputs(xs,s,f,e),S.Modulo{m}) : S.Value}:
  %Equal.sym(W.Code,T.code(),decoder(y),comp) :
    {W.walk(_,T.inputs(xs,s,f,e,p,d,h),m,xs) == G.eval(C.tree(),C.inputs(xs,s,f,e),S.Modulo{m}) : S.Value}
  %Equal.sym(G.Expr,C.tree(),U.quote(g),cap) :
    {W.walk(decoder(y),T.inputs(xs,s,f,e,p,d,h),m,xs) == G.eval(_,C.inputs(xs,s,f,e),S.Modulo{m}) : S.Value}
  %Equal.sym(W.Locals,T.inputs(xs,s,f,e,p,d,h),F.inputs(xs,p,h,d,S.bits64(s),S.bits64(f),S.bits64(e)),inputs(xs,p,d,h,s,f,e)) :
    {W.walk(decoder(y),_,m,xs) == G.eval(U.quote(g),C.inputs(xs,s,f,e),S.Modulo{m}) : S.Value}
  %source(xs,S.bits64(s),S.bits64(f),S.bits64(e),m,g,A.threshold(y),neg) :
    {W.walk(decoder(y),F.inputs(xs,p,h,d,S.bits64(s),S.bits64(f),S.bits64(e)),m,xs) == _ : S.Value}
  wasm(xs,p,d,h,y,S.bits64(s),S.bits64(f),S.bits64(e),m)

def threshold(+g: List<&2,Nat>,+b: List<&2,Nat>,+y: Nat,
    same: {b == A.digits(y) : List<&2,Nat>},
    neg: {S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.magnitude(g)) == S.word(B.value(B.expand(b,64n))) : S.Value}) ->
  {U.minus(g) == S.word(A.threshold(y)) : S.Value}:
  %same : {U.minus(g) == S.word(B.value(B.expand(_,64n))) : S.Value}
  neg

def T.execution(p0,p1,p2,p3,record,data0,header0,m):
  code(p0,record,data0,header0,64n,p1,p2,p3,m,[64n,4n,61n],exact(),U.captured(),
    threshold([64n,4n,61n],H.groups(),64n,{==},H.threshold()))
