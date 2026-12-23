import Base
import ./CloneSafety.bend as A
import ./CloneStable.bend as C
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./LayoutSchedule.bend as O
import ./RelativeRule.bend as Q
import ./RelativeStable.bend as V
import ./Semantics.bend as S
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeTotal.bend as U
import ./StorageGraph.bend as H
import ./StorageRule.bend as R
import ./StorageStable.bend as E

# The rank of the storage query is also a rank here. A tuple only skips
# some children, and every other key is inside both tables.
def run(s: S.Schedule,own: Bool,tuple: Bool,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> X.Reply:
  Q.run(s,own,S.Exact{},tuple,xs,ys,at)

def Total(+s: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @+tuple: Bool -> @ok: H.Safe(s,xs,ys,at) -> T.Success(run(s,own,tuple,xs,ys,at))

def commit(+own: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply,good: T.Success(r),
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},count: C.Held(F.Count{},S.rows(ys),r)) -> T.Success(Q.commit(own,i,r)):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{+b,+zs}:
      A.checked(Nat.is_lt(i,S.rows(zs)),X.Flagged{b,Q.changed(own,zs,i,b)},%Equal.sym(Nat,S.rows(zs),S.rows(ys),count) :
        {Nat.is_lt(i,_) == True{} : Bool} inside,Unit{})

def next(+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>) -> R.Fields():
  V.fields(t,own,S.Exact{},tuple,xs)

def onward(+op: E.Change,+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           +r: X.Reply,good: T.Success(r),same: {E.reply(op,xs,ys) == r : X.Reply},
           ok: H.Safe(t,xs,ys,D.At{D.wide(row,6n)}),rest: Total(t,own,xs)) ->
  T.Success(Q.onward(r,row,next(t,own,tuple,xs))):
  match r:
    case X.Failed{}: match good:
    case X.Flagged{True{},zs}: Unit{}
    case X.Flagged{False{},+zs}:
      +at : D.Cursor = D.At{D.wide(row,6n)}
      rest(zs,at,tuple,Equal.trans(Bool,H.valid(t,xs,zs,at),H.valid(t,xs,ys,at),True{},H.kept(t,op,xs,ys,zs,False{},at,same),ok))

def step(+s: S.Schedule,+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,active: Bool,
         ok: {Bool.pick(Bool,active,H.valid(s,xs,ys,D.At{D.wide(row,10n)}),True{}) == True{} : Bool},
         more: H.Safe(t,xs,ys,D.At{D.wide(row,6n)}),child: Total(s,own,xs),rest: Total(t,own,xs)) ->
  T.Success(Q.onward(Bool.pick(X.Reply,active,run(s,own,False{},xs,ys,D.At{D.wide(row,10n)}),X.Flagged{False{},ys}),row,next(t,own,tuple,xs))):
  match active:
    case False{}: rest(ys,D.At{D.wide(row,6n)},tuple,more)
    case True{}:
      +key : D.Cursor = D.At{D.wide(row,10n)}
      onward(E.Relative{s,own,S.Exact{},False{},key},t,own,tuple,xs,ys,row,run(s,own,False{},xs,ys,key),child(ys,key,False{},ok),{==},more,rest)

def link(+s: S.Schedule,+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
         ok: H.Safe(S.Visit{s,t},xs,ys,D.At{j}),child: Total(s,own,xs),rest: Total(t,own,xs)) ->
  T.Success(run(S.Visit{s,t},own,tuple,xs,ys,D.At{j})):
  +row = S.row_at(xs,j)
  +used = Q.active(tuple,ys,row)
  +key : D.Cursor = D.At{D.wide(row,10n)}
  +child_ok = H.valid(s,xs,ys,key)
  +inside = Nat.is_lt(j,S.rows(xs))
  +edge = Bool.pick(Bool,D.active(row),child_ok,True{})
  +more = H.valid(t,xs,ys,D.At{D.wide(row,6n)})
  +v = Q.onward(Bool.pick(X.Reply,used,run(s,own,False{},xs,ys,key),X.Flagged{False{},ys}),row,next(t,own,tuple,xs))
  A.split(D.nonnegative(j),Bool.pick(X.Reply,inside,v,X.Failed{}),X.Flagged{False{},ys},
    live =>
      +both = H.links(s,t,xs,ys,j,live,ok)
      +pair = U.right(inside,Bool.and(edge,more),both)
      A.checked(inside,v,U.left(inside,Bool.and(edge,more),both),
        step(s,t,own,tuple,xs,ys,row,used,
          V.narrower(D.active(row),Bool.not(Bool.and(tuple,Nat.is_eq(Q.kind(ys,D.wide(row,10n)),7n))),child_ok,U.left(edge,more,pair)),
          U.right(edge,more,pair),child,rest)),
    end => Unit{})

def visit(+s: S.Schedule,+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
          ok: H.Safe(S.Visit{s,t},xs,ys,at),child: Total(s,own,xs),rest: Total(t,own,xs)) -> T.Success(run(S.Visit{s,t},own,tuple,xs,ys,at)):
  match at:
    case D.Outside{}: O.impossible(ok)
    case D.NoFields{}: Unit{}
    case D.At{+j}: link(s,t,own,tuple,xs,ys,j,ok,child,rest)

def element(+s: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+shut: Bool,
            ok: {Bool.or(Bool.not(shut),H.valid(s,xs,ys,D.At{S.cell(row,1n)})) == True{} : Bool},child: Total(s,own,xs)) ->
  T.Success(Bool.pick(X.Reply,shut,run(s,own,False{},xs,ys,D.At{S.cell(row,1n)}),X.Flagged{False{},ys})):
  match shut:
    case False{}: Unit{}
    case True{}: child(ys,D.At{S.cell(row,1n)},False{},ok)

def descend(+s: S.Schedule,+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+arr: Bool,
            ok: {Bool.pick(Bool,arr,H.element(row,H.valid(s,xs,ys,D.At{S.cell(row,1n)})),
              H.valid(S.Visit{s,t},xs,ys,R.first(xs,row))) == True{} : Bool},
            child: Total(s,own,xs),loop: Total(S.Visit{s,t},own,xs)) ->
  T.Success(Bool.pick(X.Reply,arr,
    Bool.pick(X.Reply,R.closed(S.cell(row,9n),S.cell(row,2n)),run(s,own,False{},xs,ys,D.At{S.cell(row,1n)}),X.Flagged{False{},ys}),
    run(S.Visit{s,t},own,tuple,xs,ys,R.first(xs,row)))):
  match arr:
    case True{}: element(s,own,xs,ys,row,R.closed(S.cell(row,9n),S.cell(row,2n)),ok,child)
    case False{}: loop(ys,R.first(xs,row),tuple,ok)

def chosen(+s: S.Schedule,+t: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> X.Reply:
  Q.choose(own,xs,ys,row,V.child(s,own,S.Exact{},xs),V.scan(S.Visit{s,t},own,S.Exact{},xs))

def choose(+s: S.Schedule,+t: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           ok: {H.edge(s,t,xs,ys,row) == True{} : Bool},child: Total(s,own,xs),loop: Total(S.Visit{s,t},own,xs)) ->
  T.Success(chosen(s,t,own,xs,ys,row)):
  +k = S.cell(row,0n)
  +tuple = Nat.is_eq(k,13n)
  T.choose(Nat.is_eq(k,7n),X.Flagged{Q.link(own,row),ys},Bool.pick(X.Reply,Nat.is_eq(k,5n),
    Bool.pick(X.Reply,R.closed(S.cell(row,9n),S.cell(row,2n)),run(s,own,False{},xs,ys,D.At{S.cell(row,1n)}),X.Flagged{False{},ys}),
    run(S.Visit{s,t},own,tuple,xs,ys,R.first(xs,row))),Unit{},
    descend(s,t,own,tuple,xs,ys,row,Nat.is_eq(k,5n),ok,child,loop))

def counted(+s: S.Schedule,+t: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) ->
  C.Held(F.Count{},S.rows(ys),chosen(s,t,own,xs,ys,row)):
  V.choose(F.Count{},own,xs,ys,row,s,t,S.Exact{},+zs => +k => V.frame(s,F.Count{},own,S.Exact{},False{},xs,zs,D.At{k},{==}),
    +tuple => +zs => +j => V.frame(S.Visit{s,t},F.Count{},own,S.Exact{},tuple,xs,zs,j,{==}))

def query(+s: S.Schedule,+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +ok: H.Safe(S.Query{S.Visit{s,t}},xs,ys,D.At{i}),child: Total(s,own,xs),loop: Total(S.Visit{s,t},own,xs)) ->
  T.Success(run(S.Query{S.Visit{s,t}},own,tuple,xs,ys,D.At{i})):
  +p : S.Policy = S.Exact{}
  +r = chosen(s,t,own,xs,ys,S.row_at(ys,i))
  +miss = Q.commit(own,i,r)
  +v = X.select(ys,Q.lookup(own,ys,i),miss)
  +live = Nat.is_lt(i,S.rows(ys))
  +width = D.valid_key(p,i)
  A.split(X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(live,width),v,X.Failed{}),
    done => Unit{},
    +out =>
      +inside = H.inside(i,ys,out)
      %Equal.sym(Bool,live,True{},inside) : T.Success(Bool.pick(X.Reply,Bool.and(_,width),v,X.Failed{}))
      A.checked(width,v,K.width(i,H.narrow(s,t,xs,ys,i,out,ok)),T.select(ys,Q.lookup(own,ys,i),miss,
        commit(own,ys,i,r,choose(s,t,own,xs,ys,S.row_at(ys,i),H.follow(s,t,xs,ys,i,out,ok),child,loop),inside,counted(s,t,own,xs,ys,S.row_at(ys,i))))))

def dispatch(+s: S.Schedule,+t: S.Schedule,+own: Bool,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
             ok: H.Safe(S.Query{S.Visit{s,t}},xs,ys,at),child: Total(s,own,xs),loop: Total(S.Visit{s,t},own,xs)) ->
  T.Success(run(S.Query{S.Visit{s,t}},own,tuple,xs,ys,at)):
  match at:
    case D.Outside{}: O.impossible(ok)
    case D.NoFields{}: O.impossible(ok)
    case D.At{+i}: query(s,t,own,tuple,xs,ys,i,ok,child,loop)

def induction(+s: S.Schedule,+own: Bool,+xs: List<&2,List<&2,Nat>>) -> Total(s,own,xs):
  match s:
    case S.Query{S.Visit{+sub,+tail}}:
      +ys => +at => +tuple => ok => dispatch(sub,tail,own,tuple,xs,ys,at,ok,induction(sub,own,xs),induction(S.Visit{sub,tail},own,xs))
    case S.Visit{+sub,+tail}:
      +ys => +at => +tuple => ok => visit(sub,tail,own,tuple,xs,ys,at,ok,induction(sub,own,xs),induction(tail,own,xs))
    case S.NoChild{}: +ys => +at => +tuple => ok => O.impossible(ok)
    case S.Exhausted{}: +ys => +at => +tuple => ok => O.impossible(ok)
    case S.Query{S.NoChild{}}: +ys => +at => +tuple => ok => O.impossible(ok)
    case S.Query{S.Exhausted{}}: +ys => +at => +tuple => ok => O.impossible(ok)
    case S.Query{S.Query{_}}: +ys => +at => +tuple => ok => O.impossible(ok)

def total(+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  T.Success(run(R.plan(xs,ys),own,False{},xs,ys,D.At{i})):
  induction(R.plan(xs,ys),own,xs)(ys,D.At{i},False{},ok)
