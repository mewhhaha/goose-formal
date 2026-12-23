import Base
import ./BINDINGS.bend as N
import ./Capture.bend as T
import ./ClonePlan.bend as L
import ./Goose.bend as G
import ./ImageGraph.bend as J
import ./ImageTypeRule.bend as X
import ./PrefixCache.bend as K
import ./PrefixFrame.bend as F
import ./PrefixGraph.bend as H
import ./PrefixLookup.bend as Q
import ./PrefixMember.bend as A
import ./PrefixNested.bend as M
import ./PrefixRecord.bend as P
import ./PrefixRule.bend as R
import ./PrefixStable.bend as E
import ./PrefixVisit.bend as V
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as B
import ./SizeCheckRoot.bend as C
import ./SizeClass.bend as D
import ./SizeFrame.bend as I
import ./SizeGraph.bend as W
import ./SizeRoot.bend as O

# The scopes that the source builds after a cache miss.
def missed(+hit: S.Value,env: G.Env) -> G.Env:
  G.Bind{6n,S.bit(False{}),G.Bind{5n,hit,env}}

def rooting(check: Bool,p: S.Policy,env: G.Env) -> A.Query():
  +a => +r => +i => V.submit(K.guard(check,3n,T.body3()),p,17n,18n,G.Bind{0n,r,G.Bind{28n,a,env}},r,i)

def started(+a: S.Value,+r: S.Value,+at: S.Value,+j: S.Value,env: G.Env) -> G.Env:
  G.Bind{53n,S.bit(False{}),G.Bind{31n,j,G.Bind{30n,at,G.Bind{0n,r,G.Bind{29n,a,env}}}}}

def settle(w: S.Value) -> S.Value:
  S.chain(w,+t => S.apply(~S.pair,S.choose(S.first(t),S.bit(True{}),S.bit(False{})),S.second(t)))

def settled(+xs: List<&2,List<&2,Nat>>,+r: X.Reply) -> {settle(X.value(xs,r)) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},_}: {==}
    case X.Flagged{False{},_}: {==}

def scan(rest: G.Expr,p: S.Policy,env: G.Env) -> P.Scan():
  +a => +r => +at => +j => settle(G.execute(rest,started(a,r,at,j,env),p))

def record(+check: Bool,+p: S.Policy,size: G.Expr,rest: G.Expr,+r: S.Value,+i: S.Value,+env: G.Env) -> Q.Scope():
  +hit =>
    P.record(V.submit(size,p,7n,8n,missed(hit,F.input(r,i,env)),r,i),rooting(check,p,missed(hit,F.input(r,i,env))),
      scan(rest,p,missed(hit,F.input(r,i,env))),i)

def aligned(+check: Bool,+p: S.Policy,+size: G.Expr,+rest: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+k: Nat,+env: G.Env) ->
  {G.execute(G.Block{F.region(check,k,size,rest)},F.input(Y.input(xs,ys),S.word(i),env),K.policy(check,p)) ==
   Q.inspect(check,K.policy(check,p),xs,ys,i,k,record(check,K.policy(check,p),size,rest,Y.input(xs,ys),S.word(i),env)) : S.Value}:
  match check p:
    case True{} _: {==}
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}

# The root test reads its own two parameters only.
def plain(+p: S.Policy,+r: S.Value,+i: Nat,+a: S.Value,+env: G.Env) ->
  {rooting(False{},p,env)(a,r,S.word(i)) == S.seq(r,O.invoke(N.root(),p,r,i)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def strict(+r: S.Value,+i: Nat,+a: S.Value,+env: G.Env) ->
  {rooting(True{},S.Exact{},env)(a,r,S.word(i)) == S.seq(r,O.invoke(C.helper(),S.Exact{},r,i)) : S.Value}:
  {==}

def looked(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {O.invoke(N.root(),p,Y.input(xs,ys),i) == O.result(xs,S.row_at(ys,i),True{}) : S.Value}:
  +row = S.row_at(ys,i)
  +in = Nat.is_lt(i,S.rows(ys))
  +v = O.invoke(N.root(),p,Y.input(xs,ys),i)
  +reads = O.check(xs,ys,i,in)
  %inside : {v == O.result(xs,row,_) : S.Value}
  %Equal.sym(S.Value,v,S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(False{}),reads),O.expand(p,xs,ys,i)) :
    {_ == O.result(xs,row,in) : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(i,0n)),False{},sign) : {S.choose(S.bit(_),S.bit(False{}),reads) == O.result(xs,row,in) : S.Value}
  O.lookup(xs,ys,i,in)

def rooted(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+a: S.Value,+env: G.Env,
           +sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {rooting(check,K.policy(check,p),env)(a,Y.input(xs,ys),S.word(i)) == O.result(xs,S.row_at(ys,i),True{}) : S.Value}:
  match check:
    case False{}:
      +r = Y.input(xs,ys)
      Equal.trans(S.Value,rooting(False{},p,env)(a,r,S.word(i)),O.invoke(N.root(),p,r,i),O.result(xs,S.row_at(ys,i),True{}),
        plain(p,r,i,a,env),looked(p,xs,ys,i,sign,inside))
    case True{}:
      +r = Y.input(xs,ys)
      +e : S.Policy = S.Exact{}
      +one = O.invoke(C.helper(),e,r,i)
      +two = O.invoke(N.root(),e,r,i)
      +goal = O.result(xs,S.row_at(ys,i),True{})
      Equal.trans(S.Value,rooting(True{},e,env)(a,r,S.word(i)),one,goal,strict(r,i,a,env),
        Equal.trans(S.Value,one,two,goal,C.same(xs,ys,i,sign),looked(e,xs,ys,i,sign,inside)))

def small(+check: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},ok: H.Holds(check,W.allowed(xs,ys,i))) -> K.Small(check,i):
  match check:
    case False{}: {==}
    case True{}:
      +s = S.passes(1n+S.rows(xs),S.schedule(S.rows(ys),1n+S.rows(xs)))
      B.narrow(s,xs,ys,i,B.ready(s,xs,ys,i,sign,ok))

# The kind and the declaration select the first link.
def reached(+check: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Bool,+b: Bool,+at: D.Cursor,
            one: {a == True{} : Bool},two: {b == True{} : Bool},
            ok: H.Holds(check,H.valid(s,xs,ys,Bool.pick(D.Cursor,a,Bool.pick(D.Cursor,b,at,D.Outside{}),D.NoFields{})))) ->
  H.Holds(check,H.valid(s,xs,ys,at)):
  %two : H.Holds(check,H.valid(s,xs,ys,Bool.pick(D.Cursor,_,at,D.Outside{})))
  %one : H.Holds(check,H.valid(s,xs,ys,Bool.pick(D.Cursor,_,Bool.pick(D.Cursor,b,at,D.Outside{}),D.NoFields{})))
  ok

def outside(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,
            same: {S.rows(zs) == S.rows(ys) : Nat},out: {X.outside(i,ys) == False{} : Bool}) -> {X.outside(i,zs) == False{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),same) :
    {Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,_))) == False{} : Bool}
  out

# The premise of the scan holds for the rows that the size query left.
def begun(+check: Bool,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
          +i: Nat,+out: {X.outside(i,ys) == False{} : Bool},+done: {X.classify(xs,ys,i,p) == D.Sized{D.Class2{},zs} : D.Reply},
          ok: H.Holds(check,H.permitted(S.Query{s},xs,ys,i))) -> H.Holds(check,H.valid(s,xs,zs,R.first(xs,S.row_at(zs,i)))):
  +t : S.Schedule = S.Query{s}
  +at : D.Cursor = D.At{i}
  +op : E.Change = E.Size{p,i}
  +same = H.measured(p,xs,ys,i,D.Class2{},zs,done)
  +row = S.row_at(zs,i)
  +count = E.read(op,xs,ys,zs,False{},I.Count{},same,{==})
  H.descend(check,s,xs,zs,row,H.right(check,J.allowed(xs,zs,i),H.deep(s,xs,zs,row),
    H.scanned(check,s,xs,zs,i,outside(xs,ys,zs,i,count,out),
      H.entered(check,X.outside(i,zs),H.valid(t,xs,zs,at),H.moved(check,t,op,xs,ys,zs,False{},at,same,
        H.other(check,X.outside(i,ys),H.valid(t,xs,ys,at),out,ok))))))

def walked(+check: Bool,+s: S.Schedule,+p: S.Policy,+rest: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +total: Nat,+d: Nat,+a: S.Value,+at: S.Value,+env: G.Env,count: {S.rows(ys) == total : Nat},
           ok: H.Holds(check,H.valid(s,xs,ys,D.At{D.wide(S.row_at(xs,d),4n)})),more: V.Walk(check,s,rest,p,xs,total)) ->
  {scan(rest,p,env)(a,Y.input(xs,ys),at,S.word(S.cell(S.row_at(xs,d),4n))) == X.value(xs,P.walk(s,p,xs,ys,d)) : S.Value}:
  +j = S.cell(S.row_at(xs,d),4n)
  +frame = started(a,Y.input(xs,ys),at,S.word(j),env)
  +r = P.walk(s,p,xs,ys,d)
  %Equal.sym(S.Value,G.execute(rest,frame,p),X.value(xs,r),more(ys,j,frame,{==},{==},{==},count,ok)) :
    {settle(_) == X.value(xs,r) : S.Value}
  settled(xs,r)

def kept(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         done: {X.classify(xs,ys,i,p) == D.Sized{D.Class2{},zs} : D.Reply}) -> {Nat.is_lt(i,S.rows(zs)) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),E.sized(I.Count{},p,xs,ys,i,D.Class2{},zs,done,{==})) : {Nat.is_lt(i,_) == True{} : Bool}
  inside

def simulate(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat,+rest: G.Expr,
             more: V.Walk(check,S.Visit{sub,tail},rest,K.policy(check,p),xs,total)) ->
  V.Call(check,S.Query{S.Visit{sub,tail}},G.Block{F.region(check,14n,M.sizing(check,1n+total,1n+S.rows(xs)),rest)},K.policy(check,p),xs,total):
  +ys => +i => +env => +count => +ok =>
    +q = K.policy(check,p)
    +r = Y.input(xs,ys)
    +v = S.word(i)
    +s : S.Schedule = S.Visit{sub,tail}
    +c = X.classify(xs,ys,i,q)
    +size = M.sizing(check,1n+total,1n+S.rows(xs))
    +frame = missed(S.word(0n),F.input(r,v,env))
    %Equal.sym(S.Value,G.execute(G.Block{F.region(check,14n,size,rest)},F.input(r,v,env),q),
      Q.inspect(check,q,xs,ys,i,14n,record(check,q,size,rest,r,v,env)),aligned(check,p,size,rest,xs,ys,i,14n,env)) :
      {_ == X.value(xs,R.run(S.Query{s},q,xs,ys,D.At{i})) : S.Value}
    Q.looked(check,p,xs,ys,i,record(check,q,size,rest,r,v,env),R.after(xs,i,c,P.fields(s,q,xs)),
      +out => small(check,xs,ys,i,H.negative(i,ys,out),H.sized(check,s,xs,ys,i,out,ok)),
      +out => P.computed(rooting(check,q,frame),scan(rest,q,frame),s,q,xs,i,V.submit(size,q,7n,8n,frame,r,v),c,
        V.sized(check,p,xs,ys,total,i,frame,count,H.sized(check,s,xs,ys,i,out,ok)),
        +zs => +a => +done => rooted(check,p,xs,zs,i,a,frame,H.negative(i,ys,out),kept(q,xs,ys,zs,i,Q.inside(i,ys,out),done)),
        +zs => +a => +done => kind => inside =>
          +row = S.row_at(zs,i)
          +d = S.cell(row,3n)
          walked(check,s,q,rest,xs,zs,total,d,a,v,frame,
            V.rows(E.Size{q,i},xs,ys,zs,False{},total,H.measured(q,xs,ys,i,D.Class2{},zs,done),count),
            reached(check,s,xs,zs,Bool.or(Nat.is_eq(S.cell(row,0n),8n),Nat.is_eq(S.cell(row,0n),9n)),Nat.is_lt(d,S.rows(xs)),
              D.At{D.wide(S.row_at(xs,d),4n)},kind,inside,begun(check,s,q,xs,ys,zs,i,out,done,ok)),more),
        +zs => +done => kept(q,xs,ys,zs,i,Q.inside(i,ys,out),done),+zs => {==},+zs => {==}))
