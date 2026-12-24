import Base
import ./FrameFields.bend as F
import ./FrameGraph.bend as G
import ./FrameMagnitude.bend as A
import ./FrameOutcome.bend as O
import ./FrameRule.bend as E
import ./Grid.bend as L
import ./RegionCache.bend as C
import ./RegionGraphFrame.bend as T
import ./RegionMagnitude.bend as M
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./TailRule.bend as K

def Active(+g: E.Group,+row: List<&2,Nat>) -> Data:
  {G.active(F.skips(g),row) == E.active(g,row) : Bool}

def active(+g: E.Group,+row: List<&2,Nat>) -> Active(g,row):
  match g:
    case E.Owner{}: {==}
    case E.Record{}: {==}
    case E.Items{}: {==}
    case E.Payloads{}: {==}

# One field either adds its charge or, as padding, nothing.
def taken(+g: E.Group,+sub: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+k: Nat,+acc: Nat,+a: Nat,+t: Bool,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
          +ok: {Bool.pick(Bool,t,Bool.and(G.inside(F.loosens(g),ys,k),G.query(sub,xs,ys,k)),True{}) == True{} : Bool},
          +fit: A.Fits(acc,a),+small: A.Small(Nat.add(a,Bool.pick(Nat,t,G.item(sub,xs,ys,k),0n))),child: F.Queries(sub,xs,ys)) ->
  O.Outcome(xs,ys,Nat.add(a,Bool.pick(Nat,t,G.item(sub,xs,ys,k),0n)),
    Bool.pick(C.Reply,t,E.combine(S.Exact{},g,zs,k,acc,E.run(sub,K.Checked{},E.Owner{},xs,zs,D.At{k},0n)),C.Width{acc,zs})):
  match t:
    case False{}: (log,M.grow(acc,a,Nat.add(a,0n),fit,O.before(a,0n)),done,safe)
    case True{}:
      +n = G.score(sub,xs,ys,k)
      +in = G.inside(F.loosens(g),ys,k)
      +q = G.query(sub,xs,ys,k)
      F.combine(g,xs,ys,zs,log,k,acc,a,n,E.run(sub,K.Checked{},E.Owner{},xs,zs,D.At{k},0n),done,safe,U.left(in,q,ok),fit,small,
        child(zs,log,k,done,safe,U.right(in,q,ok),
          A.down(n,F.charge(ys,k,n),F.frame(ys,k,n),A.down(F.charge(ys,k,n),Nat.add(a,F.charge(ys,k,n)),O.behind(a,F.charge(ys,k,n)),small))))

def onward(+g: E.Group,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+row: List<&2,Nat>,+m: Nat,+r: C.Reply,
           +ok: {G.valid(rest,F.skips(g),F.loosens(g),xs,ys,D.At{D.wide(row,6n)}) == True{} : Bool},
           +small: A.Small(Nat.add(m,G.weight(rest,F.skips(g),xs,ys,D.At{D.wide(row,6n)}))),more: F.Fields(rest,xs,ys),good: O.Outcome(xs,ys,m,r)) ->
  O.Outcome(xs,ys,Nat.add(m,G.weight(rest,F.skips(g),xs,ys,D.At{D.wide(row,6n)})),R.onward(r,row,+zs => +j => +a => E.run(rest,K.Checked{},g,xs,zs,j,a))):
  match r:
    case C.Failed{}: good
    case C.Width{+w,+zs}:
      (+log,+fit,+done,safe) = good
      more(g,zs,log,D.At{D.wide(row,6n)},w,m,done,safe,ok,fit,small)

def field(+g: E.Group,+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+j: Nat,+acc: Nat,+a: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),f: G.Field(sub,rest,F.skips(g),F.loosens(g),xs,ys,j),
          +fit: A.Fits(acc,a),+small: A.Small(Nat.add(a,Nat.add(Bool.pick(Nat,G.active(F.skips(g),S.row_at(xs,j)),
            G.item(sub,xs,ys,D.wide(S.row_at(xs,j),10n)),0n),G.weight(rest,F.skips(g),xs,ys,D.At{D.wide(S.row_at(xs,j),6n)})))),
          child: F.Queries(sub,xs,ys),more: F.Fields(rest,xs,ys)) ->
  O.Outcome(xs,ys,Nat.add(a,Nat.add(Bool.pick(Nat,G.active(F.skips(g),S.row_at(xs,j)),
      G.item(sub,xs,ys,D.wide(S.row_at(xs,j),10n)),0n),G.weight(rest,F.skips(g),xs,ys,D.At{D.wide(S.row_at(xs,j),6n)}))),
    Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),R.onward(Bool.pick(C.Reply,E.active(g,S.row_at(xs,j)),
      E.combine(S.Exact{},g,zs,D.wide(S.row_at(xs,j),10n),acc,E.run(sub,K.Checked{},E.Owner{},xs,zs,D.At{D.wide(S.row_at(xs,j),10n)},0n)),C.Width{acc,zs}),
      S.row_at(xs,j),+us => +i => +b => E.run(rest,K.Checked{},g,xs,us,i,b)),C.Failed{})):
  (in,+ok,next) = f
  +row = S.row_at(xs,j)
  +k = D.wide(row,10n)
  +t = G.active(F.skips(g),row)
  +p = Bool.pick(Nat,t,G.item(sub,xs,ys,k),0n)
  +q = G.weight(rest,F.skips(g),xs,ys,D.At{D.wide(row,6n)})
  +most = Nat.add(a,Nat.add(p,q))
  +close : A.Small(Nat.add(Nat.add(a,p),q)) = %Equal.sym(Nat,Nat.add(Nat.add(a,p),q),most,L.assoc(a,p,q)) : A.Small(_) small
  +r = E.combine(S.Exact{},g,zs,k,acc,E.run(sub,K.Checked{},E.Owner{},xs,zs,D.At{k},0n))
  %active(g,row) :
    O.Outcome(xs,ys,most,Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),R.onward(Bool.pick(C.Reply,_,r,C.Width{acc,zs}),
      row,+us => +i => +b => E.run(rest,K.Checked{},g,xs,us,i,b)),C.Failed{}))
  O.only(xs,ys,most,Nat.is_lt(j,S.rows(xs)),R.onward(Bool.pick(C.Reply,t,r,C.Width{acc,zs}),
      row,+us => +i => +b => E.run(rest,K.Checked{},g,xs,us,i,b)),in,
    %L.assoc(a,p,q) : O.Outcome(xs,ys,_,R.onward(Bool.pick(C.Reply,t,r,C.Width{acc,zs}),row,+us => +i => +b => E.run(rest,K.Checked{},g,xs,us,i,b)))
    onward(g,rest,xs,ys,row,Nat.add(a,p),Bool.pick(C.Reply,t,r,C.Width{acc,zs}),next,close,more,
      taken(g,sub,xs,ys,zs,log,k,acc,a,t,done,safe,ok,fit,A.down(Nat.add(a,p),Nat.add(Nat.add(a,p),q),O.before(Nat.add(a,p),q),close),child)))

def reached(+g: E.Group,+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+j: Nat,+acc: Nat,+a: Nat,
            +b: Bool,on: {D.nonnegative(j) == b : Bool},+x: Nat,+r: C.Reply,
            +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+fit: A.Fits(acc,a),
            yes: @+on: {D.nonnegative(j) == True{} : Bool} -> O.Outcome(xs,ys,Nat.add(a,x),r)) ->
  O.Outcome(xs,ys,Nat.add(a,Bool.pick(Nat,b,x,0n)),Bool.pick(C.Reply,b,r,C.Width{acc,zs})):
  match b:
    case True{}: yes(on)
    case False{}: (log,M.grow(acc,a,Nat.add(a,0n),fit,O.before(a,0n)),done,safe)

def start(+g: E.Group,+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+log: T.Trace,+at: D.Cursor,+acc: Nat,+a: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
          +ok: {G.valid(S.Visit{sub,rest},F.skips(g),F.loosens(g),xs,ys,at) == True{} : Bool},+fit: A.Fits(acc,a),
          +small: A.Small(Nat.add(a,G.weight(S.Visit{sub,rest},F.skips(g),xs,ys,at))),child: F.Queries(sub,xs,ys),more: F.Fields(rest,xs,ys)) ->
  O.Outcome(xs,ys,Nat.add(a,G.weight(S.Visit{sub,rest},F.skips(g),xs,ys,at)),E.run(S.Visit{sub,rest},K.Checked{},g,xs,zs,at,acc)):
  match at:
    case D.NoFields{}: (log,M.grow(acc,a,Nat.add(a,0n),fit,O.before(a,0n)),done,safe)
    case D.Outside{}: U.impossible(Empty,ok)
    case D.At{+j}:
      +row = S.row_at(xs,j)
      +k = D.wide(row,10n)
      +x = Nat.add(Bool.pick(Nat,G.active(F.skips(g),row),G.item(sub,xs,ys,k),0n),G.weight(rest,F.skips(g),xs,ys,D.At{D.wide(row,6n)}))
      +r = Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),R.onward(Bool.pick(C.Reply,E.active(g,row),
        E.combine(S.Exact{},g,zs,k,acc,E.run(sub,K.Checked{},E.Owner{},xs,zs,D.At{k},0n)),C.Width{acc,zs}),
        row,+us => +i => +b => E.run(rest,K.Checked{},g,xs,us,i,b)),C.Failed{})
      reached(g,sub,rest,xs,ys,zs,log,j,acc,a,D.nonnegative(j),{==},x,r,done,safe,fit,
        +on => field(g,sub,rest,xs,ys,zs,log,j,acc,a,done,safe,G.field(sub,rest,F.skips(g),F.loosens(g),xs,ys,j,ok,on),fit,
          (%on : A.Small(Nat.add(a,Bool.pick(Nat,_,x,0n))) small),child,more))

def loop(+sub: S.Schedule,+rest: S.Schedule,+xs: K.Rows(),+ys: K.Rows(),child: F.Queries(sub,xs,ys),more: F.Fields(rest,xs,ys)) ->
  F.Fields(S.Visit{sub,rest},xs,ys):
  +g => +zs => +log => +at => +acc => +a => +done => +safe => +ok => +fit => +small =>
    start(g,sub,rest,xs,ys,zs,log,at,acc,a,done,safe,ok,fit,small,child,more)
