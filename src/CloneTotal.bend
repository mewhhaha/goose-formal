import Base
import ./Bits.bend as B
import ./CloneDepth.bend as L
import ./CloneGraph.bend as G
import ./ClonePreserve.bend as P
import ./CloneRule.bend as R
import ./CloneSafety.bend as A
import ./CloneStable.bend as C
import ./ImageGraph.bend as H
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./LayoutSchedule.bend as J
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeGraph.bend as M
import ./SizeTotal.bend as U

# Transport the rank for the unvisited suffix through the returned
# receiver. A true child already supplies the final answer.
def onward(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+d: Nat,+r: X.Reply,
           fit: {L.safe(d) == True{} : Bool},good: T.Success(r),
           same: {R.run(sub,S.Exact{},1n,xs,ys,D.At{D.wide(row,10n)},L.next(d)) == r : X.Reply},
           ok: G.Safe(tail,m,xs,ys,D.At{D.wide(row,6n)},d),rest: A.Total(tail,xs,False{})) ->
  T.Success(R.onward(r,row,C.rest(tail,S.Exact{},m,xs,d))):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{True{},zs}: Unit{}
    case X.Flagged{False{},+zs}:
      +at : D.Cursor = D.At{D.wide(row,6n)}
      +op : P.Change = P.Run{sub,S.Exact{},1n,D.At{D.wide(row,10n)},L.next(d)}
      rest(m,zs,at,d,fit,Equal.trans(Bool,G.valid(tail,m,xs,zs,at,d),G.valid(tail,m,xs,ys,at,d),True{},
        P.valid(tail,m,xs,ys,zs,at,d,op,False{},same),ok))

def step(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+d: Nat,active: Bool,
         +fit: {L.safe(d) == True{} : Bool},
         ok: {Bool.pick(Bool,active,G.valid(sub,1n,xs,ys,D.At{D.wide(row,10n)},L.next(d)),True{}) == True{} : Bool},
         next: G.Safe(tail,m,xs,ys,D.At{D.wide(row,6n)},d),
         child: A.Total(sub,xs,True{}),rest: A.Total(tail,xs,False{})) ->
  T.Success(R.onward(Bool.pick(X.Reply,active,R.increment(S.Exact{},d,
    R.run(sub,S.Exact{},1n,xs,ys,D.At{D.wide(row,10n)},L.next(d))),X.Flagged{False{},ys}),row,C.rest(tail,S.Exact{},m,xs,d))):
  match active:
    case False{}: rest(m,ys,D.At{D.wide(row,6n)},d,fit,next)
    case True{}:
      +key : D.Cursor = D.At{D.wide(row,10n)}
      +v = R.run(sub,S.Exact{},1n,xs,ys,key,L.next(d))
      %Equal.sym(Bool,L.safe(d),True{},fit) :
        T.Success(R.onward(Bool.pick(X.Reply,_,v,X.Failed{}),row,C.rest(tail,S.Exact{},m,xs,d)))
      onward(sub,tail,m,xs,ys,row,d,v,fit,child(1n,ys,key,L.next(d),A.next(d),ok),{==},next,rest)

def link(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+j: Nat,+d: Nat,fit: {L.safe(d) == True{} : Bool},
         ok: G.Safe(S.Visit{sub,tail},m,xs,ys,D.At{j},d),
         child: A.Total(sub,xs,True{}),rest: A.Total(tail,xs,False{})) ->
  T.Success(R.run(S.Visit{sub,tail},S.Exact{},m,xs,ys,D.At{j},d)):
  +p : S.Policy = S.Exact{}
  +row = S.row_at(xs,j)
  +used = R.active(m,row)
  +k : D.Cursor = D.At{D.wide(row,10n)}
  +j2 : D.Cursor = D.At{D.wide(row,6n)}
  +inside = Nat.is_lt(j,S.rows(xs))
  +edge = Bool.pick(Bool,used,G.valid(sub,1n,xs,ys,k,L.next(d)),True{})
  +next = G.valid(tail,m,xs,ys,j2,d)
  +r = Bool.pick(X.Reply,used,R.increment(p,d,R.run(sub,p,1n,xs,ys,k,L.next(d))),X.Flagged{False{},ys})
  +v = R.onward(r,row,C.rest(tail,p,m,xs,d))
  A.split(D.nonnegative(j),Bool.pick(X.Reply,inside,v,X.Failed{}),X.Flagged{False{},ys},
    live =>
      +args = G.links(sub,tail,m,xs,ys,j,d,live,ok)
      +both = U.right(inside,Bool.and(edge,next),args)
      A.checked(inside,v,U.left(inside,Bool.and(edge,next),args),
        step(sub,tail,m,xs,ys,row,d,used,fit,U.left(edge,next,both),U.right(edge,next,both),child,rest)),
    end => Unit{})

def visit(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+d: Nat,fit: {L.safe(d) == True{} : Bool},
          ok: G.Safe(S.Visit{sub,tail},m,xs,ys,at,d),
          child: A.Total(sub,xs,True{}),rest: A.Total(tail,xs,False{})) ->
  T.Success(R.run(S.Visit{sub,tail},S.Exact{},m,xs,ys,at,d)):
  match at:
    case D.Outside{}: J.impossible(ok)
    case D.NoFields{}: Unit{}
    case D.At{+j}: link(sub,tail,m,xs,ys,j,d,fit,ok,child,rest)

# A miss calls the full image predicate before checking depth. Its
# returned table supplies both the descent and the final publication.
def after(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+r: X.Reply,
          +same: {X.run(S.Exact{},xs,ys,i) == r : X.Reply},good: T.Success(r),
          fit: A.Limit(True{},d),out: {X.outside(i,ys) == False{} : Bool},
          inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          ok: G.Safe(S.Query{S.Visit{sub,tail}},m,xs,ys,D.At{i},d),
          child: A.Total(sub,xs,True{}),loop: A.Total(S.Visit{sub,tail},xs,False{})) ->
  T.Success(R.after(S.Exact{},xs,i,d,r,C.child(sub,S.Exact{},xs),C.fields(sub,tail,S.Exact{},xs,d))):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{True{},+zs}:
      A.commit(ys,i,d,X.Flagged{True{},zs},Unit{},inside,
        C.image(S.Exact{},xs,ys,i,zs,True{},same)(F.Count{},{==}))
    case X.Flagged{False{},+zs}:
      +s : S.Schedule = S.Query{S.Visit{sub,tail}}
      +at : D.Cursor = D.At{i}
      +eq = C.image(S.Exact{},xs,ys,i,zs,False{},same)(F.Count{},{==})
      +valid = Equal.trans(Bool,G.valid(s,m,xs,zs,at,d),G.valid(s,m,xs,ys,at,d),True{},
        P.valid(s,m,xs,ys,zs,at,d,P.Image{S.Exact{},i},False{},same),ok)
      +size = Equal.sym(Nat,S.rows(zs),S.rows(ys),eq)
      A.branch(sub,tail,xs,zs,i,d,fit,
        %size : {Nat.is_lt(i,_) == True{} : Bool} inside,
        G.follow(sub,tail,m,xs,zs,i,d,
          %size : {Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,_))) == False{} : Bool} out,valid),
        child,loop)

def query(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
          fit: A.Limit(True{},d),+ok: G.Safe(S.Query{S.Visit{sub,tail}},m,xs,ys,D.At{i},d),
          child: A.Total(sub,xs,True{}),loop: A.Total(S.Visit{sub,tail},xs,False{})) ->
  T.Success(R.run(S.Query{S.Visit{sub,tail}},S.Exact{},m,xs,ys,D.At{i},d)):
  +p : S.Policy = S.Exact{}
  +miss = R.after(p,xs,i,d,X.run(p,xs,ys,i),C.child(sub,p,xs),C.fields(sub,tail,p,xs,d))
  +v = X.select(ys,R.lookup(ys,i),miss)
  +live = Nat.is_lt(i,S.rows(ys))
  +width = D.valid_key(p,i)
  A.split(X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(live,width),v,X.Failed{}),
    done => Unit{},
    +out =>
      +both = G.named(sub,tail,m,xs,ys,i,d,out,ok)
      +a = M.allowed(xs,ys,i)
      +b = H.allowed(xs,ys,i)
      +layout = U.left(a,b,both)
      +valid = T.ready(xs,ys,i,out,layout)
      +s = T.fields(xs,ys)
      +inside = K.inside(s,xs,ys,i,valid)
      +small = K.width(i,K.narrow(s,xs,ys,i,valid))
      %Equal.sym(Bool,live,True{},inside) : T.Success(Bool.pick(X.Reply,Bool.and(_,width),v,X.Failed{}))
      A.checked(width,v,small,T.select(ys,R.lookup(ys,i),miss,
        after(sub,tail,m,xs,ys,i,d,X.run(p,xs,ys,i),{==},T.query(xs,ys,i,out,layout,U.right(a,b,both)),
          fit,out,inside,ok,child,loop))))

def dispatch(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,
             +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+d: Nat,
             fit: A.Limit(True{},d),ok: G.Safe(S.Query{S.Visit{sub,tail}},m,xs,ys,at,d),
             child: A.Total(sub,xs,True{}),loop: A.Total(S.Visit{sub,tail},xs,False{})) ->
  T.Success(R.run(S.Query{S.Visit{sub,tail}},S.Exact{},m,xs,ys,at,d)):
  match at:
    case D.Outside{}: J.impossible(ok)
    case D.NoFields{}: J.impossible(ok)
    case D.At{+i}: query(sub,tail,m,xs,ys,i,d,fit,ok,child,loop)

def induct(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+q: Bool,
           +plan: {J.valid(s,q) == True{} : Bool}) -> A.Total(s,xs,q):
  match s q:
    case S.Query{S.Visit{+sub,+tail}} True{}:
      +a = J.valid(sub,True{})
      +b = J.valid(tail,False{})
      +m => +ys => +at => +d => fit => ok =>
        dispatch(sub,tail,m,xs,ys,at,d,fit,ok,induct(sub,xs,True{},U.left(a,b,plan)),
          induct(S.Visit{sub,tail},xs,False{},plan))
    case S.Query{S.Visit{+sub,+tail}} False{}:
      U.impossible(A.Total(S.Query{S.Visit{sub,tail}},xs,False{}),plan)
    case S.Visit{+sub,+tail} False{}:
      +a = J.valid(sub,True{})
      +b = J.valid(tail,False{})
      +m => +ys => +at => +d => fit => ok =>
        visit(sub,tail,m,xs,ys,at,d,fit,ok,induct(sub,xs,True{},U.left(a,b,plan)),induct(tail,xs,False{},U.right(a,b,plan)))
    case S.Visit{+sub,+tail} True{}: U.impossible(A.Total(S.Visit{sub,tail},xs,True{}),plan)
    case S.NoChild{} _: +m => +ys => +at => +d => fit => ok => J.impossible(ok)
    case S.Exhausted{} _: +m => +ys => +at => +d => fit => ok => J.impossible(ok)
    case S.Query{S.NoChild{}} _: +m => +ys => +at => +d => fit => ok => J.impossible(ok)
    case S.Query{S.Exhausted{}} _: +m => +ys => +at => +d => fit => ok => J.impossible(ok)
    case S.Query{S.Query{_}} _: +m => +ys => +at => +d => fit => ok => J.impossible(ok)

def initial(+d: Nat) -> A.Limit(True{},S.bits64(d)):
  open => L.valid(B.low(64n,d),B.low_fits(64n,d),open)

def entry(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
          plan: {J.valid(s,True{}) == True{} : Bool},ok: G.Safe(s,1n,xs,ys,D.At{i},S.bits64(d))) ->
  T.Success(R.run(s,S.Exact{},1n,xs,ys,D.At{i},S.bits64(d))):
  induct(s,xs,True{},plan,1n,ys,D.At{i},S.bits64(d),initial(d),ok)

def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
          ok: {G.allowed(xs,ys,i,S.bits64(d)) == True{} : Bool}) ->
  T.Success(R.run(R.plan(xs,ys),S.Exact{},1n,xs,ys,D.At{i},S.bits64(d))):
  entry(R.plan(xs,ys),xs,ys,i,d,J.schedule(S.clone_budget(S.rows(ys)),1n+S.rows(xs)),ok)
