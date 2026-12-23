import Base
import ./CloneSafety.bend as A
import ./CloneStable.bend as C
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./LayoutSchedule.bend as O
import ./Semantics.bend as S
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeTotal.bend as U
import ./StorageGraph.bend as H
import ./StorageRule.bend as R
import ./StorageStable.bend as E

# A ranked query never fails: it stays inside both tables, every cache
# key is an i32, and every child has a smaller rank.
def run(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> X.Reply:
  R.run(s,S.Exact{},xs,ys,at)

def Total(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @ok: H.Safe(s,xs,ys,at) -> T.Success(run(s,xs,ys,at))

def commit(+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply,good: T.Success(r),
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},count: C.Held(F.Count{},S.rows(ys),r)) -> T.Success(R.commit(i,r)):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{+b,+zs}:
      A.checked(Nat.is_lt(i,S.rows(zs)),X.Flagged{b,R.changed(zs,i,b)},%Equal.sym(Nat,S.rows(zs),S.rows(ys),count) :
        {Nat.is_lt(i,_) == True{} : Bool} inside,Unit{})

def onward(+op: E.Change,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           +r: X.Reply,good: T.Success(r),same: {E.reply(op,xs,ys) == r : X.Reply},
           ok: H.Safe(t,xs,ys,D.At{D.wide(row,6n)}),rest: Total(t,xs)) ->
  T.Success(R.onward(r,row,E.fields(t,S.Exact{},xs))):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{False{},zs}: Unit{}
    case X.Flagged{True{},+zs}:
      +at : D.Cursor = D.At{D.wide(row,6n)}
      rest(zs,at,Equal.trans(Bool,H.valid(t,xs,zs,at),H.valid(t,xs,ys,at),True{},H.kept(t,op,xs,ys,zs,True{},at,same),ok))

def step(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,active: Bool,
         ok: {Bool.pick(Bool,active,H.valid(s,xs,ys,D.At{D.wide(row,10n)}),True{}) == True{} : Bool},
         next: H.Safe(t,xs,ys,D.At{D.wide(row,6n)}),child: Total(s,xs),rest: Total(t,xs)) ->
  T.Success(R.onward(Bool.pick(X.Reply,active,run(s,xs,ys,D.At{D.wide(row,10n)}),X.Flagged{True{},ys}),row,E.fields(t,S.Exact{},xs))):
  match active:
    case False{}: rest(ys,D.At{D.wide(row,6n)},next)
    case True{}:
      +key : D.Cursor = D.At{D.wide(row,10n)}
      onward(E.Run{s,S.Exact{},key},t,xs,ys,row,run(s,xs,ys,key),child(ys,key,ok),{==},next,rest)

def link(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
         ok: H.Safe(S.Visit{s,t},xs,ys,D.At{j}),child: Total(s,xs),rest: Total(t,xs)) ->
  T.Success(run(S.Visit{s,t},xs,ys,D.At{j})):
  +row = S.row_at(xs,j)
  +used = D.active(row)
  +key : D.Cursor = D.At{D.wide(row,10n)}
  +inside = Nat.is_lt(j,S.rows(xs))
  +edge = Bool.pick(Bool,used,H.valid(s,xs,ys,key),True{})
  +next = H.valid(t,xs,ys,D.At{D.wide(row,6n)})
  +v = R.onward(Bool.pick(X.Reply,used,run(s,xs,ys,key),X.Flagged{True{},ys}),row,E.fields(t,S.Exact{},xs))
  A.split(D.nonnegative(j),Bool.pick(X.Reply,inside,v,X.Failed{}),X.Flagged{True{},ys},
    live =>
      +both = H.links(s,t,xs,ys,j,live,ok)
      +pair = U.right(inside,Bool.and(edge,next),both)
      A.checked(inside,v,U.left(inside,Bool.and(edge,next),both),
        step(s,t,xs,ys,row,used,U.left(edge,next,pair),U.right(edge,next,pair),child,rest)),
    end => Unit{})

def visit(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
          ok: H.Safe(S.Visit{s,t},xs,ys,at),child: Total(s,xs),rest: Total(t,xs)) -> T.Success(run(S.Visit{s,t},xs,ys,at)):
  match at:
    case D.Outside{}: O.impossible(ok)
    case D.NoFields{}: Unit{}
    case D.At{+j}: link(s,t,xs,ys,j,ok,child,rest)

def element(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+shut: Bool,
            ok: {Bool.or(Bool.not(shut),H.valid(s,xs,ys,D.At{S.cell(row,1n)})) == True{} : Bool},child: Total(s,xs)) ->
  T.Success(Bool.pick(X.Reply,shut,run(s,xs,ys,D.At{S.cell(row,1n)}),X.Flagged{False{},ys})):
  match shut:
    case False{}: Unit{}
    case True{}: child(ys,D.At{S.cell(row,1n)},ok)

def descend(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+arr: Bool,
            ok: {Bool.pick(Bool,arr,H.element(row,H.valid(s,xs,ys,D.At{S.cell(row,1n)})),
              H.valid(S.Visit{s,t},xs,ys,R.first(xs,row))) == True{} : Bool},
            child: Total(s,xs),loop: Total(S.Visit{s,t},xs)) ->
  T.Success(Bool.pick(X.Reply,arr,
    Bool.pick(X.Reply,R.closed(S.cell(row,9n),S.cell(row,2n)),run(s,xs,ys,D.At{S.cell(row,1n)}),X.Flagged{False{},ys}),
    Bool.pick(X.Reply,R.variable(S.cell(row,0n),S.cell(row,5n)),X.Flagged{False{},ys},run(S.Visit{s,t},xs,ys,R.first(xs,row))))):
  match arr:
    case True{}: element(s,xs,ys,row,R.closed(S.cell(row,9n),S.cell(row,2n)),ok,child)
    case False{}:
      T.choose(R.variable(S.cell(row,0n),S.cell(row,5n)),X.Flagged{False{},ys},run(S.Visit{s,t},xs,ys,R.first(xs,row)),
        Unit{},loop(ys,R.first(xs,row),ok))

def chosen(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> X.Reply:
  R.choose(xs,ys,row,E.child(s,S.Exact{},xs),E.fields(S.Visit{s,t},S.Exact{},xs))

def choose(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           ok: {H.edge(s,t,xs,ys,row) == True{} : Bool},child: Total(s,xs),loop: Total(S.Visit{s,t},xs)) ->
  T.Success(chosen(s,t,xs,ys,row)):
  +k = S.cell(row,0n)
  +a : X.Reply = X.Flagged{Nat.is_eq(S.cell(row,10n),0n),ys}
  +b : X.Reply = X.Flagged{Nat.is_ne(S.cell(row,11n),0n),ys}
  +c = Bool.pick(X.Reply,Nat.is_eq(k,5n),
    Bool.pick(X.Reply,R.closed(S.cell(row,9n),S.cell(row,2n)),run(s,xs,ys,D.At{S.cell(row,1n)}),X.Flagged{False{},ys}),
    Bool.pick(X.Reply,R.variable(k,S.cell(row,5n)),X.Flagged{False{},ys},run(S.Visit{s,t},xs,ys,R.first(xs,row))))
  T.choose(Nat.is_eq(k,3n),a,Bool.pick(X.Reply,Nat.is_eq(k,7n),b,c),Unit{},
    T.choose(Nat.is_eq(k,7n),b,c,Unit{},descend(s,t,xs,ys,row,Nat.is_eq(k,5n),ok,child,loop)))

def counted(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) ->
  C.Held(F.Count{},S.rows(ys),chosen(s,t,xs,ys,row)):
  E.choose(F.Count{},xs,ys,row,s,t,S.Exact{},+zs => +k => E.frame(s,F.Count{},S.Exact{},xs,zs,D.At{k},{==}),
    +zs => +j => E.frame(S.Visit{s,t},F.Count{},S.Exact{},xs,zs,j,{==}))

def query(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +ok: H.Safe(S.Query{S.Visit{s,t}},xs,ys,D.At{i}),child: Total(s,xs),loop: Total(S.Visit{s,t},xs)) ->
  T.Success(run(S.Query{S.Visit{s,t}},xs,ys,D.At{i})):
  +p : S.Policy = S.Exact{}
  +r = chosen(s,t,xs,ys,S.row_at(ys,i))
  +miss = R.commit(i,r)
  +v = X.select(ys,R.lookup(ys,i),miss)
  +live = Nat.is_lt(i,S.rows(ys))
  +width = D.valid_key(p,i)
  A.split(X.outside(i,ys),X.Flagged{True{},ys},Bool.pick(X.Reply,Bool.and(live,width),v,X.Failed{}),
    done => Unit{},
    +out =>
      +inside = H.inside(i,ys,out)
      %Equal.sym(Bool,live,True{},inside) : T.Success(Bool.pick(X.Reply,Bool.and(_,width),v,X.Failed{}))
      A.checked(width,v,K.width(i,H.narrow(s,t,xs,ys,i,out,ok)),T.select(ys,R.lookup(ys,i),miss,
        commit(ys,i,r,choose(s,t,xs,ys,S.row_at(ys,i),H.follow(s,t,xs,ys,i,out,ok),child,loop),inside,counted(s,t,xs,ys,S.row_at(ys,i))))))

def dispatch(+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
             ok: H.Safe(S.Query{S.Visit{s,t}},xs,ys,at),child: Total(s,xs),loop: Total(S.Visit{s,t},xs)) ->
  T.Success(run(S.Query{S.Visit{s,t}},xs,ys,at)):
  match at:
    case D.Outside{}: O.impossible(ok)
    case D.NoFields{}: O.impossible(ok)
    case D.At{+i}: query(s,t,xs,ys,i,ok,child,loop)

def induction(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Total(s,xs):
  match s:
    case S.Query{S.Visit{+sub,+tail}}:
      +ys => +at => ok => dispatch(sub,tail,xs,ys,at,ok,induction(sub,xs),induction(S.Visit{sub,tail},xs))
    case S.Visit{+sub,+tail}: +ys => +at => ok => visit(sub,tail,xs,ys,at,ok,induction(sub,xs),induction(tail,xs))
    case S.NoChild{}: +ys => +at => ok => O.impossible(ok)
    case S.Exhausted{}: +ys => +at => ok => O.impossible(ok)
    case S.Query{S.NoChild{}}: +ys => +at => ok => O.impossible(ok)
    case S.Query{S.Exhausted{}}: +ys => +at => ok => O.impossible(ok)
    case S.Query{S.Query{_}}: +ys => +at => ok => O.impossible(ok)

def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  T.Success(run(R.plan(xs,ys),xs,ys,D.At{i})):
  induction(R.plan(xs,ys),xs)(ys,D.At{i},ok)
