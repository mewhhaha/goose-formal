import Base
import ./ClonePlan.bend as L
import ./CloneSafety.bend as A
import ./CloneStable.bend as C
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./LayoutSchedule.bend as O
import ./PrefixGraph.bend as H
import ./PrefixLookup.bend as Q
import ./PrefixRecord.bend as P
import ./PrefixQuery.bend as N
import ./PrefixRule.bend as R
import ./PrefixStable.bend as E
import ./PrefixVisit.bend as I
import ./Semantics.bend as S
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeGraph.bend as W
import ./SizeSafety.bend as V
import ./SizeTotal.bend as U

# A permitted query never fails: it stays inside both tables, every
# cache key is an i32, and every nested query has its own premise.
def run(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> X.Reply:
  R.run(s,S.Exact{},xs,ys,at)

def Safe(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> Data:
  {H.valid(s,xs,ys,at) == True{} : Bool}

def Total(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @ok: Safe(s,xs,ys,at) -> T.Success(run(s,xs,ys,at))

def commit(+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply,good: T.Success(r),
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},count: C.Held(F.Count{},S.rows(ys),r)) -> T.Success(R.commit(i,r)):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{+b,+zs}:
      A.checked(Nat.is_lt(i,S.rows(zs)),X.Flagged{b,R.changed(zs,i,b)},%Equal.sym(Nat,S.rows(zs),S.rows(ys),count) :
        {Nat.is_lt(i,_) == True{} : Bool} inside,Unit{})

def negate(+r: X.Reply,good: T.Success(r)) -> T.Success(R.negate(r)):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{_,_}: Unit{}

def framed(+xs: List<&2,List<&2,Nat>>,+k: Nat,+r: D.Reply,good: U.Good(r),
           image: @+zs: List<&2,List<&2,Nat>> -> @done: {r == D.Sized{D.Class1{},zs} : D.Reply} -> {T.allowed(xs,zs,k) == True{} : Bool}) ->
  T.Success(R.framed(S.Exact{},xs,k,r)):
  match r:
    case D.Failed{}: match good:
    case D.Sized{D.Class0{},_}: Unit{}
    case D.Sized{D.Class2{},_}: Unit{}
    case D.Sized{D.Class1{},+zs}: negate(X.run(S.Exact{},xs,zs,k),T.total(xs,zs,k,image(zs,{==})))

# A completed step changes memo cells only, so the next step keeps its
# premise.
def onward(+op: E.Change,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,
           +r: X.Reply,good: T.Success(r),same: {E.reply(op,xs,ys) == r : X.Reply},
           ok: Safe(t,xs,ys,D.At{k}),rest: Total(t,xs)) -> T.Success(R.either(r,E.child(t,S.Exact{},xs,k))):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{True{},zs}: Unit{}
    case X.Flagged{False{},+zs}: rest(zs,D.At{k},H.moved(True{},t,op,xs,ys,zs,False{},D.At{k},same,ok))

def member(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,
           +shape: {L.valid(s,True{}) == True{} : Bool},+ok: Safe(s,xs,ys,D.At{k}),child: Total(s,xs)) ->
  T.Success(E.reply(E.Member{s,S.Exact{},k},xs,ys)):
  +p : S.Policy = S.Exact{}
  +c = X.classify(xs,ys,k,p)
  onward(E.Test{p,k},s,xs,ys,k,R.framed(p,xs,k,c),
    framed(xs,k,c,V.total(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),xs)(ys,D.At{k},D.Class0{},
        I.first(W.allowed(xs,ys,k),T.allowed(xs,ys,k),True{},H.member(True{},s,xs,ys,k,shape,ok))),
      +zs => +done => I.second(W.allowed(xs,zs,k),T.allowed(xs,zs,k),True{},H.member(True{},s,xs,zs,k,shape,
        H.moved(True{},s,E.Size{p,k},xs,ys,zs,False{},D.At{k},H.measured(p,xs,ys,k,D.Class1{},zs,done),ok)))),
    {==},ok,child)

def step(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,active: Bool,
         shape: {L.valid(s,True{}) == True{} : Bool},
         ok: {Bool.pick(Bool,active,H.valid(s,xs,ys,D.At{D.wide(row,10n)}),True{}) == True{} : Bool},
         next: Safe(t,xs,ys,D.At{D.wide(row,6n)}),child: Total(s,xs),rest: Total(t,xs)) ->
  T.Success(R.either(Bool.pick(X.Reply,active,E.reply(E.Member{s,S.Exact{},D.wide(row,10n)},xs,ys),X.Flagged{False{},ys}),
    E.child(t,S.Exact{},xs,D.wide(row,6n)))):
  match active:
    case False{}: rest(ys,D.At{D.wide(row,6n)},next)
    case True{}:
      +k = D.wide(row,10n)
      +op : E.Change = E.Member{s,S.Exact{},k}
      onward(op,t,xs,ys,D.wide(row,6n),E.reply(op,xs,ys),member(s,xs,ys,k,shape,ok,child),{==},next,rest)

def link(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
         shape: {L.valid(s,True{}) == True{} : Bool},ok: Safe(S.Visit{s,t},xs,ys,D.At{j}),child: Total(s,xs),rest: Total(t,xs)) ->
  T.Success(run(S.Visit{s,t},xs,ys,D.At{j})):
  +row = S.row_at(xs,j)
  +used = D.active(row)
  +inside = Nat.is_lt(j,S.rows(xs))
  +edge = Bool.pick(Bool,used,H.valid(s,xs,ys,D.At{D.wide(row,10n)}),True{})
  +next = H.valid(t,xs,ys,D.At{D.wide(row,6n)})
  +v = R.either(Bool.pick(X.Reply,used,E.reply(E.Member{s,S.Exact{},D.wide(row,10n)},xs,ys),X.Flagged{False{},ys}),
    E.child(t,S.Exact{},xs,D.wide(row,6n)))
  A.split(D.nonnegative(j),Bool.pick(X.Reply,inside,v,X.Failed{}),X.Flagged{False{},ys},
    live =>
      +both = H.links(True{},s,t,xs,ys,j,live,ok)
      +pair = U.right(inside,Bool.and(edge,next),both)
      A.checked(inside,v,U.left(inside,Bool.and(edge,next),both),
        step(s,t,xs,ys,row,used,shape,U.left(edge,next,pair),U.right(edge,next,pair),child,rest)),
    end => Unit{})

def visit(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
          shape: {L.valid(s,True{}) == True{} : Bool},ok: Safe(S.Visit{s,t},xs,ys,at),child: Total(s,xs),rest: Total(t,xs)) ->
  T.Success(run(S.Visit{s,t},xs,ys,at)):
  match at:
    case D.Outside{}: O.impossible(ok)
    case D.NoFields{}: Unit{}
    case D.At{+j}: link(s,t,xs,ys,j,shape,ok,child,rest)

# The root test reads the declaration that the first link came from.
def owned(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: Bool,+b: Bool,+sign: Bool,+inside: Bool,
          +root: Bool,+at: D.Cursor,+r: X.Reply,good: T.Success(r),
          ok: Safe(S.Visit{s,t},xs,ys,Bool.pick(D.Cursor,Bool.or(a,b),Bool.pick(D.Cursor,inside,at,D.Outside{}),D.NoFields{}))) ->
  T.Success(Bool.pick(X.Reply,Bool.and(a,sign),Bool.pick(X.Reply,inside,
    Bool.pick(X.Reply,root,X.Flagged{False{},ys},r),X.Failed{}),r)):
  match a sign inside root:
    case False{} _ _ _: good
    case True{} False{} _ _: good
    case True{} True{} True{} True{}: Unit{}
    case True{} True{} True{} False{}: good
    case True{} True{} False{} _: O.impossible(ok)

def after(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,good: U.Good(r),
          kept: P.Kept(i,r),next: @+zs: List<&2,List<&2,Nat>> -> @done: {r == D.Sized{D.Class2{},zs} : D.Reply} ->
            Safe(S.Visit{s,t},xs,zs,R.first(xs,S.row_at(zs,i))),loop: Total(S.Visit{s,t},xs)) ->
  T.Success(R.after(xs,i,r,E.fields(S.Visit{s,t},S.Exact{},xs))):
  match r:
    case D.Failed{}: match good:
    case D.Sized{D.Class0{},_}: Unit{}
    case D.Sized{D.Class1{},_}: Unit{}
    case D.Sized{D.Class2{},+zs}:
      +row = S.row_at(zs,i)
      +d = S.cell(row,3n)
      +at = R.first(xs,row)
      +rest = run(S.Visit{s,t},xs,zs,at)
      +ok = next(zs,{==})
      A.checked(Nat.is_lt(i,S.rows(zs)),R.owned(xs,row,rest,zs),kept(zs,{==}),
        owned(s,t,xs,zs,Nat.is_eq(S.cell(row,0n),8n),Nat.is_eq(S.cell(row,0n),9n),D.nonnegative(d),Nat.is_lt(d,S.rows(xs)),
          D.root(S.row_at(xs,d)),D.At{D.wide(S.row_at(xs,d),4n)},rest,loop(zs,at,ok),ok))

def query(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +ok: {H.permitted(S.Query{S.Visit{s,t}},xs,ys,i) == True{} : Bool},loop: Total(S.Visit{s,t},xs)) ->
  T.Success(run(S.Query{S.Visit{s,t}},xs,ys,D.At{i})):
  +p : S.Policy = S.Exact{}
  +c = X.classify(xs,ys,i,p)
  +r = R.after(xs,i,c,E.fields(S.Visit{s,t},p,xs))
  +miss = R.commit(i,r)
  +v = X.select(ys,R.lookup(ys,i),miss)
  +live = Nat.is_lt(i,S.rows(ys))
  +width = D.valid_key(p,i)
  A.split(X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(live,width),v,X.Failed{}),
    done => Unit{},
    +out =>
      +inside = Q.inside(i,ys,out)
      +sized = H.sized(True{},S.Visit{s,t},xs,ys,i,out,ok)
      %Equal.sym(Bool,live,True{},inside) : T.Success(Bool.pick(X.Reply,Bool.and(_,width),v,X.Failed{}))
      A.checked(width,v,K.width(i,N.small(True{},xs,ys,i,H.negative(i,ys,out),sized)),T.select(ys,R.lookup(ys,i),miss,
        commit(ys,i,r,
          after(s,t,xs,i,c,V.total(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),xs)(ys,D.At{i},D.Class0{},sized),
            +zs => +done => N.kept(p,xs,ys,zs,i,inside,done),
            +zs => +done => N.begun(True{},S.Visit{s,t},p,xs,ys,zs,i,out,done,ok),loop),
          inside,E.after(F.Count{},S.rows(ys),p,xs,i,c,S.Visit{s,t},E.classified(F.Count{},p,xs,ys,i,{==}),
            +zs => +j => E.frame(S.Visit{s,t},F.Count{},p,xs,zs,j,{==}))))))

def dispatch(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
             ok: Safe(S.Query{S.Visit{s,t}},xs,ys,at),loop: Total(S.Visit{s,t},xs)) ->
  T.Success(run(S.Query{S.Visit{s,t}},xs,ys,at)):
  match at:
    case D.Outside{}: O.impossible(ok)
    case D.NoFields{}: O.impossible(ok)
    case D.At{+i}: query(s,t,xs,ys,i,H.entered(True{},X.outside(i,ys),H.valid(S.Query{S.Visit{s,t}},xs,ys,D.At{i}),ok),loop)

def induction(+s: S.Schedule,+shape: Bool,+xs: List<&2,List<&2,Nat>>,+plan: {L.valid(s,shape) == True{} : Bool}) -> Total(s,xs):
  match s shape:
    case S.Query{S.Visit{+sub,+tail}} True{}:
      +ys => +at => ok => dispatch(sub,tail,xs,ys,at,ok,induction(S.Visit{sub,tail},False{},xs,plan))
    case S.Visit{+sub,+tail} False{}:
      +a = L.valid(sub,True{})
      +b = L.valid(tail,False{})
      +ys => +at => ok => visit(sub,tail,xs,ys,at,O.head(a,b,O.both(a,b,plan)),ok,
        induction(sub,True{},xs,O.head(a,b,O.both(a,b,plan))),induction(tail,False{},xs,O.tail(a,b,O.both(a,b,plan))))
    case S.NoChild{} True{}: +ys => +at => ok => O.impossible(ok)
    case S.Exhausted{} False{}: +ys => +at => ok => O.impossible(ok)
    case S.Query{S.NoChild{}} True{}: O.absurd(Total(S.Query{S.NoChild{}},xs),O.impossible(plan))
    case S.Query{S.Exhausted{}} True{}: O.absurd(Total(S.Query{S.Exhausted{}},xs),O.impossible(plan))
    case S.Query{S.Query{t}} True{}: O.absurd(Total(S.Query{S.Query{t}},xs),O.impossible(plan))
    case S.NoChild{} False{}: O.absurd(Total(S.NoChild{},xs),O.impossible(plan))
    case S.Exhausted{} True{}: O.absurd(Total(S.Exhausted{},xs),O.impossible(plan))
    case S.Query{fields} False{}: O.absurd(Total(S.Query{fields},xs),O.impossible(plan))
    case S.Visit{sub,tail} True{}: O.absurd(Total(S.Visit{sub,tail},xs),O.impossible(plan))

# The root alone may start outside the table.
def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  T.Success(run(R.plan(xs,ys),xs,ys,D.At{i})):
  +links : Nat = 1n+S.rows(xs)
  +sub = S.schedule(S.rows(ys),links)
  +tail = S.passes(S.rows(xs),sub)
  query(sub,tail,xs,ys,i,ok,induction(S.Visit{sub,tail},False{},xs,L.schedule(1n+S.rows(ys),S.rows(xs))))
