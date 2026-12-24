import Base
import ./Bits.bend as B
import ./FlagField.bend as L
import ./FrameCache.bend as F
import ./FrameRule.bend as R
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./RegionGraph.bend as A
import ./RegionRows.bend as V
import ./RegionRule.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as J
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./StageFrame.bend as G
import ./TailGraph.bend as Y
import ./TailCount.bend as T
import ./TailRule.bend as U

# A frame size query keeps the number of types, whatever it answers.
def Kept(n: Nat,r: C.Reply) -> Type:
  V.Held(H.Count{},n,r)

def pick(+n: Nat,+b: Bool,-x: C.Reply,-y: C.Reply,l: Kept(n,x),r: Kept(n,y)) -> Kept(n,Bool.pick(C.Reply,b,x,y)):
  match b:
    case True{}: l
    case False{}: r

def moved(+n: Nat,+zs: U.Rows(),-r: C.Reply,same: {S.rows(zs) == n : Nat},held: Kept(S.rows(zs),r)) -> Kept(n,r):
  %same : Kept(_,r)
  held

def allow(+n: Nat,+check: U.Mode,+ok: Bool,-r: C.Reply,held: Kept(n,r)) -> Kept(n,R.allow(check,ok,r)):
  match check ok:
    case U.Plain{_} _: held
    case U.Checked{} True{}: held
    case U.Checked{} False{}: Unit{}

def read(+n: Nat,+r: X.Reply,held: V.ImageHeld(H.Count{},n,r)) -> T.Count(n,r):
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}: held

def imaged(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+i: Nat) -> T.Count(S.rows(zs),R.imaged(check,xs,zs,i)):
  T.allow(S.rows(zs),check,A.call(xs,zs,i),X.run(U.policy(check),xs,zs,i),
    read(S.rows(zs),X.run(U.policy(check),xs,zs,i),V.image(H.Count{},U.policy(check),xs,zs,i,{==})))

def tailed(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+i: Nat) -> T.Count(S.rows(zs),R.tailed(check,xs,zs,i)):
  T.allow(S.rows(zs),check,Y.allowed(xs,zs,i),U.run(1n+S.rows(zs),check,xs,zs,i),T.run(S.rows(zs),1n+S.rows(zs),check,xs)(i)(zs,{==}))

def width(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+i: Nat) -> Kept(S.rows(zs),R.width(check,xs,zs,i)):
  +plan = S.schedule(1n+S.rows(zs),1n+S.rows(xs))
  allow(S.rows(zs),check,A.allowed(xs,zs,i),Q.run(plan,U.policy(check),1n,xs,zs,D.At{i},0n),
    V.frame(plan,H.Count{},U.policy(check),1n,xs,zs,D.At{i},0n,{==}))

def total(+n: Nat,+ok: Bool,+w: Nat,+zs: U.Rows(),same: {S.rows(zs) == n : Nat}) -> Kept(n,Q.add(S.checked(ok,w),zs)):
  match ok:
    case True{}: same
    case False{}: Unit{}

def summed(+p: S.Policy,+n: Nat,+a: Nat,+b: Nat,+zs: U.Rows(),same: {S.rows(zs) == n : Nat}) -> Kept(n,R.plus(p,a,b,zs)):
  match p:
    case S.Exact{}: total(n,S.safe(S.Plus{},63n,a,b),S.sum(64n,a,b),zs,same)
    case S.Modulo{_}: same

def lessened(+p: S.Policy,+n: Nat,+a: Nat,+b: Nat,+zs: U.Rows(),same: {S.rows(zs) == n : Nat}) ->
  Kept(n,Q.add(S.calculate(S.Minus{},False{},p,S.word(a),S.word(b)),zs)):
  match p:
    case S.Exact{}: total(n,S.safe(S.Minus{},63n,a,b),S.difference(64n,a,b),zs,same)
    case S.Modulo{_}: same

def add(+p: S.Policy,+n: Nat,+a: Nat,+r: C.Reply,held: Kept(n,r)) -> Kept(n,R.add(p,a,r)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+w,+zs}: summed(p,n,a,w,zs,held)

def component(+n: Nat,+a: Bool,+b: Bool,+c: Bool,+ys: U.Rows(),-r: C.Reply,same: {S.rows(ys) == n : Nat},held: Kept(n,r)) ->
  Kept(n,Bool.pick(C.Reply,a,Bool.pick(C.Reply,b,Bool.pick(C.Reply,c,C.Width{10n,ys},r),C.Failed{}),r)):
  match a b c:
    case False{} _ _: held
    case True{} False{} _: Unit{}
    case True{} True{} True{}: same
    case True{} True{} False{}: held

def combine(+p: S.Policy,+n: Nat,+g: R.Group,+ys: U.Rows(),+k: Nat,+a: Nat,+r: C.Reply,+same: {S.rows(ys) == n : Nat},held: Kept(n,r)) ->
  Kept(n,R.combine(p,g,ys,k,a,r)):
  match g r:
    case R.Owner{} _:
      add(p,n,a,R.component(ys,k,r),component(n,D.nonnegative(k),Nat.is_lt(k,S.rows(ys)),R.encoded(S.row_at(ys,k)),ys,r,same,held))
    case R.Record{} C.Failed{}: Unit{}
    case R.Record{} C.Width{+w,+zs}:
      +v = Q.add(S.calculate(S.Minus{},False{},p,S.word(w),S.word(S.cell(S.row_at(zs,k),7n))),zs)
      pick(n,Nat.is_lt(k,S.rows(zs)),R.add(p,a,v),C.Failed{},add(p,n,a,v,
        lessened(p,n,w,S.cell(S.row_at(zs,k),7n),zs,held)),Unit{})
    case R.Items{} _:
      -one = Bool.pick(C.Reply,R.pointer(S.row_at(ys,k)),R.plus(p,a,8n,ys),R.add(p,a,r))
      pick(n,Nat.is_lt(k,S.rows(ys)),one,C.Failed{},pick(n,R.pointer(S.row_at(ys,k)),R.plus(p,a,8n,ys),R.add(p,a,r),
        summed(p,n,a,8n,ys,same),add(p,n,a,r,held)),Unit{})
    case R.Payloads{} C.Failed{}: Unit{}
    case R.Payloads{} C.Width{w,zs}: held

# The size after one visit of a field.
def field(+p: S.Policy,+n: Nat,+g: R.Group,+ys: U.Rows(),+row: List<&2,Nat>,+a: Nat,+r: C.Reply,+same: {S.rows(ys) == n : Nat},held: Kept(n,r)) ->
  Kept(n,Bool.pick(C.Reply,R.active(g,row),R.combine(p,g,ys,D.wide(row,10n),a,r),C.Width{a,ys})):
  pick(n,R.active(g,row),R.combine(p,g,ys,D.wide(row,10n),a,r),C.Width{a,ys},combine(p,n,g,ys,D.wide(row,10n),a,r,same,held),same)

def Rest(-rest: R.Rest()) -> Type:
  @+zs: U.Rows() -> @+j: D.Cursor -> @+a: Nat -> Kept(S.rows(zs),rest(zs,j,a))

def onward(+n: Nat,+row: List<&2,Nat>,+r: C.Reply,-rest: R.Rest(),held: Kept(n,r),ih: Rest(rest)) -> Kept(n,Q.onward(r,row,rest)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+w,+zs}: moved(n,zs,rest(zs,D.At{D.wide(row,6n)},w),held,ih(zs,D.At{D.wide(row,6n)},w))

# An enum adds its tag offset and the pointer of its region.
def pointed(+p: S.Policy,+n: Nat,+yes: Bool,+m: Nat,+zs: U.Rows(),same: {S.rows(zs) == n : Nat}) ->
  Kept(n,Bool.pick(C.Reply,yes,R.plus(p,m,8n,zs),C.Width{m,zs})):
  match yes:
    case True{}: summed(p,n,m,8n,zs,same)
    case False{}: same

def region(+p: S.Policy,+n: Nat,+m: Nat,+r: C.Reply,held: Kept(n,r)) -> Kept(n,R.region(p,m,r)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+w,+zs}:
      pointed(p,n,Cmp.is_gt(Z.compare(w,0n)),m,zs,held)

def tagged(+n: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+r: C.Reply,held: Kept(n,r)) -> Kept(n,R.tagged(check,xs,i,r)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+m,+zs}: region(U.policy(check),n,m,R.width(check,xs,zs,i),moved(n,zs,R.width(check,xs,zs,i),held,width(check,xs,zs,i)))

def payload(+n: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+r: C.Reply,held: Kept(n,r)) -> Kept(n,R.payload(check,xs,i,r)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+m,+zs}:
      +k = S.cell(S.row_at(zs,i),11n)
      pick(n,Nat.is_lt(i,S.rows(zs)),R.tagged(check,xs,i,R.plus(U.policy(check),k,m,zs)),C.Failed{},
        tagged(n,check,xs,i,R.plus(U.policy(check),k,m,zs),summed(U.policy(check),n,k,m,zs,held)),Unit{})

def Child(-child: R.Child()) -> Type:
  @+zs: U.Rows() -> @+k: Nat -> Kept(S.rows(zs),child(zs,k))

def Fields(-fields: R.Fields()) -> Type:
  @+g: R.Group -> @+zs: U.Rows() -> @+j: D.Cursor -> @+a: Nat -> Kept(S.rows(zs),fields(g,zs,j,a))

def finish(+n: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+g: R.Group,+r: C.Reply,held: Kept(n,r)) -> Kept(n,R.finish(check,xs,i,g,r)):
  match g:
    case R.Owner{}: held
    case R.Record{}: held
    case R.Items{}: held
    case R.Payloads{}: payload(n,check,xs,i,r,held)

def aggregate(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+plan: R.Decision,fields: R.Fields(),ih: Fields(fields)) ->
  Kept(S.rows(zs),R.aggregate(check,xs,zs,i,plan,fields)):
  match plan:
    case R.Fixed{m}: {==}
    case R.Fold{+g,+first,+seed}: finish(S.rows(zs),check,xs,i,g,fields(g,zs,first,seed),ih(g,zs,first,seed))

def tail(+n: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+r: X.Reply,child: R.Child(),fields: R.Fields(),
         held: T.Count(n,r),ih: Child(child),more: Fields(fields)) -> Kept(n,R.tail(check,xs,i,r,child,fields)):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},+zs}:
      +t = S.cell(S.row_at(zs,i),16n)
      +k = D.wide(S.row_at(xs,t),10n)
      moved(n,zs,R.tail(check,xs,i,X.Flagged{True{},zs},child,fields),held,
        pick(S.rows(zs),Bool.and(Nat.is_lt(i,S.rows(zs)),Nat.is_lt(t,S.rows(xs))),R.add(U.policy(check),8n,child(zs,k)),C.Failed{},
          add(U.policy(check),S.rows(zs),8n,child(zs,k),ih(zs,k)),Unit{}))
    case X.Flagged{False{},+zs}:
      +plan = R.decide(xs,S.row_at(zs,i))
      moved(n,zs,R.tail(check,xs,i,X.Flagged{False{},zs},child,fields),held,
        pick(S.rows(zs),Nat.is_lt(i,S.rows(zs)),R.aggregate(check,xs,zs,i,plan,fields),C.Failed{},
          aggregate(check,xs,zs,i,plan,fields,more),Unit{}))

def owner(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+q: Maybe<&2,Bool>,child: R.Child(),fields: R.Fields(),
          ih: Child(child),more: Fields(fields)) -> Kept(S.rows(zs),R.owner(check,xs,zs,i,q,child,fields)):
  match q:
    case None{}: Unit{}
    case Some{True{}}: more(R.Owner{},zs,R.declared(xs,S.cell(S.row_at(zs,i),3n)),0n)
    case Some{False{}}: tail(S.rows(zs),check,xs,i,R.tailed(check,xs,zs,i),child,fields,tailed(check,xs,zs,i),ih,more)

def choose(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,child: R.Child(),fields: R.Fields(),
           ih: Child(child),more: Fields(fields)) -> Kept(S.rows(zs),R.choose(check,xs,zs,i,child,fields)):
  -one = R.owner(check,xs,zs,i,R.root(xs,S.row_at(zs,i)),child,fields)
  pick(S.rows(zs),Nat.is_lt(i,S.rows(zs)),one,C.Failed{},
    owner(check,xs,zs,i,R.root(xs,S.row_at(zs,i)),child,fields,ih,more),Unit{})

def self(+n: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+r: X.Reply,child: R.Child(),fields: R.Fields(),
         held: T.Count(n,r),ih: Child(child),more: Fields(fields)) -> Kept(n,R.self(check,xs,i,r,child,fields)):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},zs}: held
    case X.Flagged{False{},+zs}:
      moved(n,zs,R.choose(check,xs,zs,i,child,fields),held,choose(check,xs,zs,i,child,fields,ih,more))

def image(+n: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+r: X.Reply,child: R.Child(),fields: R.Fields(),
          held: T.Count(n,r),ih: Child(child),more: Fields(fields)) -> Kept(n,R.image(check,xs,i,r,child,fields)):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},zs}: held
    case X.Flagged{False{},+zs}:
      moved(n,zs,R.self(check,xs,i,U.self(check,xs,zs,i),child,fields),held,
        self(S.rows(zs),check,xs,i,U.self(check,xs,zs,i),child,fields,T.self(S.rows(zs),check,xs,i)(zs,{==}),ih,more))

def commit(+n: Nat,+i: Nat,+r: C.Reply,held: Kept(n,r)) -> Kept(n,F.write(i,r)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+w,+zs}:
      +a = C.prepared(zs,i)
      +b = S.replaced(a,i,26n,w)
      pick(n,Nat.is_lt(i,S.rows(zs)),C.Width{w,F.changed(zs,i,w)},C.Failed{},
        Equal.trans(Nat,S.rows(F.changed(zs,i,w)),S.rows(b),n,M.length(b,i,25n,L.marked_word(21n,M.bits(b,i))),
          Equal.trans(Nat,S.rows(b),S.rows(a),n,M.length(a,i,26n,w),
            Equal.trans(Nat,S.rows(a),S.rows(zs),n,I.size(zs,i,B.low(32n,i)),held))),Unit{})

# The rule's two continuations for one schedule node.
def below(s: S.Schedule,+check: U.Mode,xs: U.Rows()) -> R.Child():
  +zs => +k => R.run(s,check,R.Owner{},xs,zs,D.At{k},0n)

def loops(s: S.Schedule,+check: U.Mode,xs: U.Rows()) -> R.Fields():
  +g => +zs => +j => +a => R.run(s,check,g,xs,zs,j,a)

def query(+s: S.Schedule,+t: S.Schedule,+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,
          ih: Child(below(s,check,xs)),more: Fields(loops(t,check,xs))) ->
  Kept(S.rows(zs),R.query(check,xs,zs,i,below(s,check,xs),loops(t,check,xs))):
  +n = S.rows(zs)
  +valid = Bool.and(Nat.is_lt(i,S.rows(zs)),D.valid_key(U.policy(check),i))
  +old : C.Reply = C.Width{F.cached(zs,i),zs}
  -r = R.allow(check,J.small(i),R.image(check,xs,i,R.imaged(check,xs,zs,i),below(s,check,xs),loops(t,check,xs)))
  pick(n,X.outside(i,zs),C.Width{0n,zs},Bool.pick(C.Reply,valid,Bool.pick(C.Reply,F.hit(zs,i),old,F.write(i,r)),C.Failed{}),{==},
    pick(n,valid,Bool.pick(C.Reply,F.hit(zs,i),old,F.write(i,r)),C.Failed{},pick(n,F.hit(zs,i),old,F.write(i,r),{==},
      commit(n,i,R.allow(check,J.small(i),R.image(check,xs,i,R.imaged(check,xs,zs,i),below(s,check,xs),loops(t,check,xs))),
        allow(n,check,J.small(i),R.image(check,xs,i,R.imaged(check,xs,zs,i),below(s,check,xs),loops(t,check,xs)),image(n,check,xs,i,R.imaged(check,xs,zs,i),below(s,check,xs),loops(t,check,xs),imaged(check,xs,zs,i),ih,more)))),Unit{}))

def visited(+p: S.Policy,+g: R.Group,+xs: U.Rows(),+zs: U.Rows(),+at: D.Cursor,+acc: Nat,child: @+k: Nat -> C.Reply,rest: R.Rest(),
            ih: @+k: Nat -> Kept(S.rows(zs),child(k)),more: Rest(rest)) -> Kept(S.rows(zs),R.visit(p,g,xs,zs,at,acc,child,rest)):
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: Unit{}
    case D.At{+j}:
      +n = S.rows(zs)
      +row = S.row_at(xs,j)
      +k = D.wide(row,10n)
      +r = child(k)
      +next = Bool.pick(C.Reply,R.active(g,row),R.combine(p,g,zs,k,acc,r),C.Width{acc,zs})
      -go = Q.onward(next,row,rest)
      pick(n,D.nonnegative(j),Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),go,C.Failed{}),C.Width{acc,zs},
        pick(n,Nat.is_lt(j,S.rows(xs)),go,C.Failed{},onward(n,row,next,rest,field(p,n,g,zs,row,acc,r,{==},ih(k)),more),Unit{}),{==})

def frame(+s: S.Schedule,+check: U.Mode,+g: R.Group,+xs: U.Rows(),+zs: U.Rows(),+at: D.Cursor,+acc: Nat) ->
  Kept(S.rows(zs),R.run(s,check,g,xs,zs,at,acc)):
  match s at:
    case S.Query{S.Visit{+sub,+rest}} D.At{+i}:
      query(sub,S.Visit{sub,rest},check,xs,zs,i,
        +ts => +k => frame(sub,check,R.Owner{},xs,ts,D.At{k},0n),
        +h => +ts => +j => +a => frame(S.Visit{sub,rest},check,h,xs,ts,j,a))
    case S.Visit{+sub,+rest} _:
      visited(U.policy(check),g,xs,zs,at,acc,+k => R.run(sub,check,R.Owner{},xs,zs,D.At{k},0n),
        +ts => +j => +a => R.run(rest,check,g,xs,ts,j,a),
        +k => frame(sub,check,R.Owner{},xs,zs,D.At{k},0n),+ts => +j => +a => frame(rest,check,g,xs,ts,j,a))
    case S.Query{S.Visit{_,_}} D.NoFields{}: Unit{}
    case S.Query{S.Visit{_,_}} D.Outside{}: Unit{}
    case S.Query{S.NoChild{}} _: Unit{}
    case S.Query{S.Exhausted{}} _: Unit{}
    case S.Query{S.Query{_}} _: Unit{}
    case S.NoChild{} _: Unit{}
    case S.Exhausted{} _: Unit{}
