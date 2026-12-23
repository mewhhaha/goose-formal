import Base
import ./Capture.bend as T
import ./ClonePlan.bend as L
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as V
import ./LinkedGuard.bend as J
import ./PrefixCache.bend as K
import ./PrefixFrame.bend as F
import ./PrefixGraph.bend as H
import ./PrefixMember.bend as A
import ./PrefixNested.bend as N
import ./PrefixRule.bend as R
import ./PrefixStable.bend as E
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as P
import ./SizeGraph.bend as W

# Every call keeps the row count, so the nested queries that the root
# expanded for its own tables still fit.
def Call(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+env: G.Env ->
  @count: {S.rows(ys) == total : Nat} -> @ok: H.Holds(check,H.permitted(s,xs,ys,i)) ->
  {G.execute(code,F.input(Y.input(xs,ys),S.word(i),env),p) == X.value(xs,R.run(s,p,xs,ys,D.At{i})) : S.Value}

def link(j: Nat) -> D.Cursor:
  D.At{S.link(True{},j)}

def Walk(+check: Bool,+s: S.Schedule,+code: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+j: Nat -> @+env: G.Env ->
  @r: {G.lookup(env,0n) == Y.input(xs,ys) : S.Value} -> @i: {G.lookup(env,31n) == S.word(j) : S.Value} ->
  @clear: {G.lookup(env,53n) == S.bit(False{}) : S.Value} -> @count: {S.rows(ys) == total : Nat} ->
  @ok: H.Holds(check,H.valid(s,xs,ys,link(j))) ->
  {G.execute(code,env,p) == X.value(xs,R.run(s,p,xs,ys,link(j))) : S.Value}

def submit(code: G.Expr,p: S.Policy,record: Nat,slot: Nat,env: G.Env,+r: S.Value,+k: S.Value) -> S.Value:
  S.seq(r,S.seq(k,G.execute(code,G.Bind{slot,k,G.Bind{record,r,env}},p)))

def scope(slot: Nat,+a: S.Value,+r: S.Value,i: S.Value,env: G.Env) -> G.Env:
  G.Bind{0n,r,G.Bind{slot,a,G.Bind{32n,i,env}}}

def measure(code: G.Expr,p: S.Policy,env: G.Env,+r: S.Value,+i: S.Value,k: S.Value) -> S.Value:
  submit(code,p,7n,8n,G.Bind{32n,i,env},r,k)

def image(code: G.Expr,p: S.Policy,env: G.Env,+i: S.Value) -> A.Query():
  +a => +r => +k => submit(code,p,35n,36n,scope(34n,a,r,i,env),r,k)

def child(code: G.Expr,p: S.Policy,env: G.Env,+i: S.Value) -> A.Query():
  +a => +r => +k => submit(code,p,0n,1n,scope(51n,a,r,i,env),r,k)

def advance(+t: S.Value,env: G.Env) -> G.Env:
  G.Bind{0n,S.second(S.first(t)),G.Bind{53n,S.first(S.first(t)),G.Bind{31n,S.second(t),G.Bind{54n,t,env}}}}

def back(p: S.Policy,rest: G.Expr,env: G.Env,+t: S.Value) -> S.Value:
  +a = S.first(S.first(t))
  +r = S.second(S.first(t))
  S.seq(t,S.seq(S.second(t),S.seq(a,S.seq(r,S.choose(a,S.apply(~S.pair,a,r),G.execute(rest,advance(t,env),p))))))

def push(+j: S.Value,+i: S.Value,v: S.Value) -> S.Value:
  S.chain(v,+q => S.bind(S.second(q),+r => S.bind(S.first(q),+f =>
    S.apply(~S.pair,S.apply(~S.pair,f,r),S.choose(f,j,A.column(r,4n,i,6n))))))

def pass(+p: S.Policy,size: G.Expr,test: G.Expr,code: G.Expr,rest: G.Expr,+env: G.Env,+r: S.Value,+j: S.Value,+i: S.Value) -> S.Value:
  back(p,rest,env,S.seq(i,push(j,i,A.member(r,i,measure(size,p,env,r,i,A.key(r,i)),image(test,p,env,i),child(code,p,env,i)))))

def turn(+p: S.Policy,size: G.Expr,test: G.Expr,code: G.Expr,rest: G.Expr,+env: G.Env,+r: S.Value,+j: S.Value,+a: S.Value) -> S.Value:
  S.choose(S.binary(S.SignedGe32{},S.Exact{},j,S.word(0n)),pass(p,size,test,code,rest,env,r,j,A.borrow(r,4n,S.widen32(j))),
    S.apply(~S.pair,a,r))

def split(+p: S.Policy,+size: G.Expr,+test: G.Expr,+code: G.Expr,+rest: G.Expr,+env: G.Env) ->
  {G.execute(F.visit(size,test,code,rest),env,p) ==
    turn(p,size,test,code,rest,env,G.lookup(env,0n),G.lookup(env,31n),G.lookup(env,53n)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def body(+p: S.Policy,size: G.Expr,test: G.Expr,code: G.Expr,rest: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
         ys: List<&2,List<&2,Nat>>,+j: Nat,ok: Bool) -> S.Value:
  pass(p,size,test,code,rest,env,Y.input(xs,ys),S.word(j),
    S.second(S.apply(~S.pair,S.within(ok,S.Good{S.Row{S.row_at(xs,S.link(True{},j))}}),S.word(S.link(True{},j)))))

def aligned(+p: S.Policy,+size: G.Expr,+test: G.Expr,+code: G.Expr,+rest: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {turn(p,size,test,code,rest,env,Y.input(xs,ys),S.word(j),S.bit(False{})) ==
   S.choose(S.bit(Cmp.is_ge(Z.compare32(j,0n))),body(p,size,test,code,rest,env,xs,ys,j,Nat.is_lt(S.link(True{},j),S.rows(xs))),
     X.value(xs,X.Flagged{False{},ys})) : S.Value}:
  {==}

def onward(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,r: X.Reply) -> X.Reply:
  R.either(r,+zs => R.run(s,p,xs,zs,D.At{D.wide(row,6n)}))

# What the remaining links need once this member has changed the table.
def Next(+check: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+at: D.Cursor,+total: Nat,r: X.Reply) -> Type:
  match r:
    case X.Failed{}: Unit
    case X.Flagged{True{},_}: Unit
    case X.Flagged{False{},+ys}: {S.rows(ys) == total : Nat} & H.Holds(check,H.valid(s,xs,ys,at))

def forward(+check: Bool,+t: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat,+rest: G.Expr,+env: G.Env,
            +j: Nat,+i: Nat,+r: X.Reply,inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
            ok: Next(check,t,xs,D.At{D.wide(S.row_at(xs,i),6n)},total,r),more: Walk(check,t,rest,p,xs,total)) ->
  {back(p,rest,env,push(S.word(j),S.word(i),X.value(xs,r))) == X.value(xs,onward(t,p,xs,S.row_at(xs,i),r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},+ys}:
      (count,safe) = ok
      +row = S.row_at(xs,i)
      +old = X.value(xs,X.Flagged{False{},ys})
      +state = S.apply(~S.pair,old,S.word(S.cell(row,6n)))
      %Equal.sym(S.Value,A.column(Y.input(xs,ys),4n,S.word(i),6n),S.word(S.cell(row,6n)),A.opened(xs,ys,i,6n,inside)) :
        {back(p,rest,env,S.apply(~S.pair,old,_)) == X.value(xs,R.run(t,p,xs,ys,D.At{D.wide(row,6n)})) : S.Value}
      more(ys,S.cell(row,6n),advance(state,env),{==},{==},{==},count,safe)

def rows(+op: E.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+b: Bool,+total: Nat,
         same: E.Done(xs,ys,zs,op,b),count: {S.rows(ys) == total : Nat}) -> {S.rows(zs) == total : Nat}:
  Equal.trans(Nat,S.rows(zs),S.rows(ys),total,E.read(op,xs,ys,zs,b,P.Count{},same,{==}),count)

# The premise on the rest reads no memo cell, so it survives the member.
def transfer(+check: Bool,+op: E.Change,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,
             +at: D.Cursor,+r: X.Reply,count: {S.rows(ys) == total : Nat},ok: H.Holds(check,H.valid(t,xs,ys,at)),
             +done: {E.reply(op,xs,ys) == r : X.Reply}) -> Next(check,t,xs,at,total,r):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},_}: Unit{}
    case X.Flagged{False{},+zs}: (rows(op,xs,ys,zs,False{},total,done,count),H.moved(check,t,op,xs,ys,zs,False{},at,done,ok))

def update(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,
           +i: Nat,+take: Bool,+at: D.Cursor,count: {S.rows(ys) == total : Nat},ok: H.Holds(check,H.valid(t,xs,ys,at))) ->
  Next(check,t,xs,at,total,A.updated(s,p,xs,ys,i,take)):
  match take:
    case False{}: (count,ok)
    case True{}:
      +k = D.wide(S.row_at(xs,i),10n)
      +op : E.Change = E.Member{s,p,k}
      transfer(check,op,t,xs,ys,total,at,A.update(s,p,xs,i,X.classify(xs,ys,k,p)),count,ok,{==})

def sized(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,+k: Nat,+env: G.Env,
          count: {S.rows(ys) == total : Nat},ok: H.Holds(check,W.allowed(xs,ys,k))) ->
  {submit(N.sizing(check,1n+total,1n+S.rows(xs)),K.policy(check,p),7n,8n,env,Y.input(xs,ys),S.word(k)) ==
   D.value(xs,X.classify(xs,ys,k,K.policy(check,p))) : S.Value}:
  %count : {submit(N.sizing(check,1n+_,1n+S.rows(xs)),K.policy(check,p),7n,8n,env,Y.input(xs,ys),S.word(k)) ==
    D.value(xs,X.classify(xs,ys,k,K.policy(check,p))) : S.Value}
  N.size(check,p,xs,ys,k,env,ok)

def imaged(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,+k: Nat,+env: G.Env,
           count: {S.rows(ys) == total : Nat},ok: H.Holds(check,V.allowed(xs,ys,k))) ->
  {submit(N.imaging(check,1n+total,1n+S.rows(xs)),K.policy(check,p),35n,36n,env,Y.input(xs,ys),S.word(k)) ==
   X.value(xs,X.run(K.policy(check,p),xs,ys,k)) : S.Value}:
  %count : {submit(N.imaging(check,1n+_,1n+S.rows(xs)),K.policy(check,p),35n,36n,env,Y.input(xs,ys),S.word(k)) ==
    X.value(xs,X.run(K.policy(check,p),xs,ys,k)) : S.Value}
  N.image(check,p,xs,ys,k,env,ok)

def first(+a: Bool,+b: Bool,+check: Bool,ok: H.Holds(check,a) & H.Holds(check,b)) -> H.Holds(check,a):
  (x,y) = ok
  x

def second(+a: Bool,+b: Bool,+check: Bool,ok: H.Holds(check,a) & H.Holds(check,b)) -> H.Holds(check,b):
  (x,y) = ok
  y

def joined(+check: Bool,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,
           +code: G.Expr,+env: G.Env,+i: Nat,+inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool},
           +shape: {L.valid(s,True{}) == True{} : Bool},+count: {S.rows(ys) == total : Nat},
           +ok: H.Holds(check,H.valid(s,xs,ys,D.At{D.wide(S.row_at(xs,i),10n)})),
           ih: Call(check,s,code,K.policy(check,p),xs,total)) ->
  {A.joined(measure(N.sizing(check,1n+total,1n+S.rows(xs)),K.policy(check,p),env,Y.input(xs,ys),S.word(i),A.key(Y.input(xs,ys),S.word(i))),
     image(N.imaging(check,1n+total,1n+S.rows(xs)),K.policy(check,p),env,S.word(i)),
     child(code,K.policy(check,p),env,S.word(i)),S.word(i)) ==
   X.value(xs,A.update(s,K.policy(check,p),xs,i,X.classify(xs,ys,D.wide(S.row_at(xs,i),10n),K.policy(check,p)))) : S.Value}:
  +q = K.policy(check,p)
  +v = S.word(i)
  +k = D.wide(S.row_at(xs,i),10n)
  +r = Y.input(xs,ys)
  +c = X.classify(xs,ys,k,q)
  +n : Nat = 1n+S.rows(xs)
  +size = N.sizing(check,1n+total,n)
  +test = N.imaging(check,1n+total,n)
  +at : D.Cursor = D.At{k}
  %Equal.sym(S.Value,A.key(r,v),S.word(k),A.child_key(xs,ys,i,inside)) :
    {A.joined(measure(size,q,env,r,v,_),image(test,q,env,v),child(code,q,env,v),v) == X.value(xs,A.update(s,q,xs,i,c)) : S.Value}
  A.combined(image(test,q,env,v),child(code,q,env,v),s,q,xs,i,measure(size,q,env,r,v,S.word(k)),c,
    sized(check,p,xs,ys,total,k,G.Bind{32n,v,env},count,
      first(W.allowed(xs,ys,k),V.allowed(xs,ys,k),check,H.member(check,s,xs,ys,k,shape,ok))),inside,
    +zs => +a => +done =>
      +same = H.measured(q,xs,ys,k,D.Class1{},zs,done)
      +op : E.Change = E.Size{q,k}
      imaged(check,p,xs,zs,total,k,scope(34n,a,Y.input(xs,zs),v,env),rows(op,xs,ys,zs,False{},total,same,count),
        second(W.allowed(xs,zs,k),V.allowed(xs,zs,k),check,H.member(check,s,xs,zs,k,shape,H.moved(check,s,op,xs,ys,zs,False{},at,same,ok)))),
    +zs => +a => +done =>
      +op : E.Change = E.Test{q,k}
      ih(zs,k,scope(51n,a,Y.input(xs,zs),v,env),rows(op,xs,ys,zs,False{},total,done,count),
        H.entered(check,X.outside(k,zs),H.valid(s,xs,zs,at),H.moved(check,s,op,xs,ys,zs,False{},at,done,ok))))

def Later(+check: Bool,+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) -> Type:
  H.Holds(check,H.valid(t,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)})) &
  H.Holds(check,Bool.pick(Bool,D.active(S.row_at(xs,j)),H.valid(s,xs,ys,D.At{D.wide(S.row_at(xs,j),10n)}),True{}))

def guarded(+check: Bool,+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
            live: {D.nonnegative(j) == True{} : Bool},ok: H.Holds(check,H.valid(S.Visit{s,t},xs,ys,D.At{j}))) -> Later(check,s,t,xs,ys,j):
  +row = S.row_at(xs,j)
  +a = Bool.pick(Bool,D.active(row),H.valid(s,xs,ys,D.At{D.wide(row,10n)}),True{})
  +b = H.valid(t,xs,ys,D.At{D.wide(row,6n)})
  +pair = H.right(check,Nat.is_lt(j,S.rows(xs)),Bool.and(a,b),H.links(check,s,t,xs,ys,j,live,ok))
  (H.right(check,a,b,pair),H.left(check,a,b,pair))

def used(+check: Bool,+a: Bool,+b: Bool,yes: {a == True{} : Bool},ok: H.Holds(check,Bool.pick(Bool,a,b,True{}))) -> H.Holds(check,b):
  %yes : H.Holds(check,Bool.pick(Bool,_,b,True{}))
  ok

def taken(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,
          +code: G.Expr,+rest: G.Expr,+env: G.Env,+j: Nat,+inside: {Nat.is_lt(S.link(True{},j),S.rows(xs)) == True{} : Bool},
          +shape: {L.valid(s,True{}) == True{} : Bool},+count: {S.rows(ys) == total : Nat},ok: Later(check,s,t,xs,ys,S.link(True{},j)),
          ih: Call(check,s,code,K.policy(check,p),xs,total),more: Walk(check,t,rest,K.policy(check,p),xs,total)) ->
  {body(K.policy(check,p),N.sizing(check,1n+total,1n+S.rows(xs)),N.imaging(check,1n+total,1n+S.rows(xs)),code,rest,env,xs,ys,j,True{}) ==
   X.value(xs,onward(t,K.policy(check,p),xs,S.row_at(xs,S.link(True{},j)),
     A.updated(s,K.policy(check,p),xs,ys,S.link(True{},j),D.active(S.row_at(xs,S.link(True{},j)))))) : S.Value}:
  (after,sub) = ok
  +sub = sub
  +i = S.link(True{},j)
  +q = K.policy(check,p)
  +r = Y.input(xs,ys)
  +v = S.word(i)
  +row = S.row_at(xs,i)
  +n : Nat = 1n+S.rows(xs)
  +size = N.sizing(check,1n+total,n)
  +test = N.imaging(check,1n+total,n)
  +out = A.updated(s,q,xs,ys,i,D.active(row))
  +sized = measure(size,q,env,r,v,A.key(r,v))
  %Equal.sym(S.Value,A.member(r,v,sized,image(test,q,env,v),child(code,q,env,v)),X.value(xs,out),
    A.visited(s,q,xs,ys,i,sized,image(test,q,env,v),child(code,q,env,v),inside,
      yes => joined(check,s,p,xs,ys,total,code,env,i,inside,shape,count,
        used(check,D.active(row),H.valid(s,xs,ys,D.At{D.wide(row,10n)}),yes,sub),ih))) :
    {back(q,rest,env,push(S.word(j),v,_)) == X.value(xs,onward(t,q,xs,row,out)) : S.Value}
  forward(check,t,q,xs,total,rest,env,j,i,out,inside,
    update(check,s,t,q,xs,ys,total,i,D.active(row),D.At{D.wide(row,6n)},count,after),more)

def checked(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+total: Nat,
            +code: G.Expr,+rest: G.Expr,+env: G.Env,+j: Nat,+live: Bool,+inside: Bool,
            sign: {D.nonnegative(S.link(True{},j)) == live : Bool},bound: {Nat.is_lt(S.link(True{},j),S.rows(xs)) == inside : Bool},
            shape: {L.valid(s,True{}) == True{} : Bool},count: {S.rows(ys) == total : Nat},
            ok: H.Holds(check,H.valid(S.Visit{s,t},xs,ys,link(j))),
            ih: Call(check,s,code,K.policy(check,p),xs,total),more: Walk(check,t,rest,K.policy(check,p),xs,total)) ->
  {S.choose(S.bit(live),body(K.policy(check,p),N.sizing(check,1n+total,1n+S.rows(xs)),N.imaging(check,1n+total,1n+S.rows(xs)),code,rest,env,xs,ys,j,inside),
     X.value(xs,X.Flagged{False{},ys})) ==
   X.value(xs,Bool.pick(X.Reply,live,Bool.pick(X.Reply,inside,onward(t,K.policy(check,p),xs,S.row_at(xs,S.link(True{},j)),
     A.updated(s,K.policy(check,p),xs,ys,S.link(True{},j),D.active(S.row_at(xs,S.link(True{},j))))),X.Failed{}),X.Flagged{False{},ys})) : S.Value}:
  match live inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: taken(check,s,t,p,xs,ys,total,code,rest,env,j,bound,shape,count,guarded(check,s,t,xs,ys,S.link(True{},j),sign,ok),ih,more)

def simulate(+check: Bool,+s: S.Schedule,+t: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+total: Nat,+code: G.Expr,+rest: G.Expr,
             shape: {L.valid(s,True{}) == True{} : Bool},
             ih: Call(check,s,code,K.policy(check,p),xs,total),more: Walk(check,t,rest,K.policy(check,p),xs,total)) ->
  Walk(check,S.Visit{s,t},F.visit(N.sizing(check,1n+total,1n+S.rows(xs)),N.imaging(check,1n+total,1n+S.rows(xs)),code,rest),K.policy(check,p),xs,total):
  +ys => +j => +env => r => c => clear => count => ok =>
    +q = K.policy(check,p)
    +owner = Y.input(xs,ys)
    +size = N.sizing(check,1n+total,1n+S.rows(xs))
    +test = N.imaging(check,1n+total,1n+S.rows(xs))
    +i = S.link(True{},j)
    +old = X.value(xs,X.Flagged{False{},ys})
    +inner = body(q,size,test,code,rest,env,xs,ys,j,Nat.is_lt(i,S.rows(xs)))
    +goal = X.value(xs,R.run(S.Visit{s,t},q,xs,ys,D.At{i}))
    %Equal.sym(S.Value,G.execute(F.visit(size,test,code,rest),env,q),
      turn(q,size,test,code,rest,env,G.lookup(env,0n),G.lookup(env,31n),G.lookup(env,53n)),split(q,size,test,code,rest,env)) : {_ == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,0n),owner,r) :
      {turn(q,size,test,code,rest,env,_,G.lookup(env,31n),G.lookup(env,53n)) == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,31n),S.word(j),c) :
      {turn(q,size,test,code,rest,env,owner,_,G.lookup(env,53n)) == goal : S.Value}
    %Equal.sym(S.Value,G.lookup(env,53n),S.bit(False{}),clear) :
      {turn(q,size,test,code,rest,env,owner,S.word(j),_) == goal : S.Value}
    %Equal.sym(S.Value,turn(q,size,test,code,rest,env,owner,S.word(j),S.bit(False{})),
      S.choose(S.bit(Cmp.is_ge(Z.compare32(j,0n))),inner,old),aligned(q,size,test,code,rest,env,xs,ys,j)) : {_ == goal : S.Value}
    %Equal.sym(Cmp,Z.compare32(j,0n),Z.compare(i,0n),J.zero(j)) : {S.choose(S.bit(Cmp.is_ge(_)),inner,old) == goal : S.Value}
    checked(check,s,t,p,xs,ys,total,code,rest,env,j,D.nonnegative(i),Nat.is_lt(i,S.rows(xs)),{==},{==},shape,count,ok,ih,more)
