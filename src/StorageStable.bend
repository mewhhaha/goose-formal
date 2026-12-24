import Base
import ./CloneStable.bend as C
import ./ImageTypeRule.bend as X
import ./MemoStable.bend as K
import ./Semantics.bend as S
import ./RelativeRule.bend as Q
import ./RelativeStable.bend as L
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./StorageRule.bend as R

# A storage query only writes the two memo columns, so every other cell
# and the row count survive it. This holds at any schedule and policy.
def child(+sub: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> R.Child():
  +ys => +k => R.run(sub,p,xs,ys,D.At{k})

def fields(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> R.Fields():
  +ys => +at => R.run(s,p,xs,ys,at)

def commit(+q: H.Probe,+old: Nat,+i: Nat,+r: X.Reply,safe: {H.observable(q) == True{} : Bool},
           held: C.Held(q,old,r)) -> C.Held(q,old,R.commit(i,r)):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{+b,+ys}:
      +out = R.changed(ys,i,b)
      C.pick(q,old,Nat.is_lt(i,S.rows(ys)),X.Flagged{b,out},X.Failed{},
        Equal.trans(Nat,H.read(q,out),H.read(q,ys),old,K.update(q,ys,i,12n,b,safe,K.storage()),held),Unit{})

def Child(+q: H.Probe,child: R.Child()) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> C.Held(q,H.read(q,ys),child(ys,i))

def Fields(+q: H.Probe,fields: R.Fields()) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> C.Held(q,H.read(q,ys),fields(ys,at))

def choose(+q: H.Probe,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           +sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,
           ih: Child(q,child(sub,p,xs)),walk: Fields(q,fields(S.Visit{sub,tail},p,xs))) ->
  C.Held(q,H.read(q,ys),R.choose(xs,ys,row,child(sub,p,xs),fields(S.Visit{sub,tail},p,xs))):
  +old = H.read(q,ys)
  +k = S.cell(row,0n)
  +key = S.cell(row,1n)
  +at = R.first(xs,row)
  +no : X.Reply = X.Flagged{False{},ys}
  +a : X.Reply = X.Flagged{Nat.is_eq(S.cell(row,10n),0n),ys}
  +b : X.Reply = X.Flagged{Nat.is_ne(S.cell(row,11n),0n),ys}
  +item = R.run(sub,p,xs,ys,D.At{key})
  +scan = R.run(S.Visit{sub,tail},p,xs,ys,at)
  +open = R.closed(S.cell(row,9n),S.cell(row,2n))
  +en = R.variable(k,S.cell(row,5n))
  +c = Bool.pick(X.Reply,open,item,no)
  +d = Bool.pick(X.Reply,en,no,scan)
  +e = Bool.pick(X.Reply,Nat.is_eq(k,5n),c,d)
  C.pick(q,old,Nat.is_eq(k,3n),a,Bool.pick(X.Reply,Nat.is_eq(k,7n),b,e),{==},
    C.pick(q,old,Nat.is_eq(k,7n),b,e,{==},
      C.pick(q,old,Nat.is_eq(k,5n),c,d,C.pick(q,old,open,item,no,ih(ys,key),{==}),
        C.pick(q,old,en,no,scan,{==},walk(ys,at)))))

def query(+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +sub: S.Schedule,+tail: S.Schedule,safe: {H.observable(q) == True{} : Bool},
          ih: Child(q,child(sub,p,xs)),walk: Fields(q,fields(S.Visit{sub,tail},p,xs))) ->
  C.Held(q,H.read(q,ys),R.query(p,xs,ys,i,child(sub,p,xs),fields(S.Visit{sub,tail},p,xs))):
  +old = H.read(q,ys)
  +r = R.choose(xs,ys,S.row_at(ys,i),child(sub,p,xs),fields(S.Visit{sub,tail},p,xs))
  +v = X.select(ys,R.lookup(ys,i),R.commit(i,r))
  +ok = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i))
  C.pick(q,old,X.outside(i,ys),X.Flagged{True{},ys},Bool.pick(X.Reply,ok,v,X.Failed{}),{==},
    C.pick(q,old,ok,v,X.Failed{},C.select(q,ys,R.lookup(ys,i),R.commit(i,r),
      commit(q,old,i,r,safe,choose(q,xs,ys,S.row_at(ys,i),sub,tail,p,ih,walk))),Unit{}))

def onward(+q: H.Probe,+old: Nat,+r: X.Reply,+row: List<&2,Nat>,+tail: S.Schedule,+p: S.Policy,
           +xs: List<&2,List<&2,Nat>>,held: C.Held(q,old,r),next: Fields(q,fields(tail,p,xs))) ->
  C.Held(q,old,R.onward(r,row,fields(tail,p,xs))):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{False{},zs}: held
    case X.Flagged{True{},+zs}:
      +at : D.Cursor = D.At{D.wide(row,6n)}
      %held : C.Held(q,_,R.run(tail,p,xs,zs,at))
      next(zs,at)

def visit(+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
          +sub: S.Schedule,+tail: S.Schedule,ih: Child(q,child(sub,p,xs)),next: Fields(q,fields(tail,p,xs))) ->
  C.Held(q,H.read(q,ys),R.visit(xs,ys,at,child(sub,p,xs,ys),fields(tail,p,xs))):
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: Unit{}
    case D.At{+j}:
      +old = H.read(q,ys)
      +row = S.row_at(xs,j)
      +k = D.wide(row,10n)
      +item = R.run(sub,p,xs,ys,D.At{k})
      +skip : X.Reply = X.Flagged{True{},ys}
      +out = Bool.pick(X.Reply,D.active(row),item,skip)
      +later = R.onward(out,row,fields(tail,p,xs))
      +ok = Nat.is_lt(j,S.rows(xs))
      C.pick(q,old,D.nonnegative(j),Bool.pick(X.Reply,ok,later,X.Failed{}),skip,
        C.pick(q,old,ok,later,X.Failed{},onward(q,old,out,row,tail,p,xs,
          C.pick(q,old,D.active(row),item,skip,ih(ys,k),{==}),next),Unit{}),{==})

def frame(+s: S.Schedule,+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +at: D.Cursor,+safe: {H.observable(q) == True{} : Bool}) ->
  C.Held(q,H.read(q,ys),R.run(s,p,xs,ys,at)):
  match s at:
    case S.Query{S.Visit{+sub,+tail}} D.At{+i}:
      query(q,p,xs,ys,i,sub,tail,safe,+zs => +k => frame(sub,q,p,xs,zs,D.At{k},safe),
        +zs => +j => frame(S.Visit{sub,tail},q,p,xs,zs,j,safe))
    case S.Visit{+sub,+tail} +cursor:
      visit(q,p,xs,ys,cursor,sub,tail,+zs => +k => frame(sub,q,p,xs,zs,D.At{k},safe),
        +zs => +j => frame(tail,q,p,xs,zs,j,safe))
    case S.Query{S.Visit{_,_}} D.Outside{}: Unit{}
    case S.Query{S.Visit{_,_}} D.NoFields{}: Unit{}
    case S.Query{S.Query{_}} _: Unit{}
    case S.Query{S.NoChild{}} _: Unit{}
    case S.Query{S.Exhausted{}} _: Unit{}
    case S.NoChild{} _: Unit{}
    case S.Exhausted{} _: Unit{}

# Name one completed run, so that later facts can quote it unevaluated.
type Change is Data:
  Run{s: S.Schedule,p: S.Policy,at: D.Cursor}
  Relative{s: S.Schedule,own: Bool,p: S.Policy,tuple: Bool,at: D.Cursor}

def reply(op: Change,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> X.Reply:
  match op:
    case Run{s,p,at}: R.run(s,p,xs,ys,at)
    case Relative{s,own,p,tuple,at}: Q.run(s,own,p,tuple,xs,ys,at)

def Done(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>,op: Change,b: Bool) -> Data:
  {reply(op,xs,ys) == X.Flagged{b,zs} : X.Reply}

def read(+op: Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
         +b: Bool,+q: H.Probe,same: Done(xs,ys,zs,op,b),safe: {H.stable(q) == True{} : Bool}) ->
  {H.read(q,zs) == H.read(q,ys) : Nat}:
  match op:
    case Run{s,p,at}:
      %same : C.Held(q,H.read(q,ys),_)
      frame(s,q,p,xs,ys,at,H.accepted(q,safe))
    case Relative{s,own,p,tuple,at}:
      %same : C.Held(q,H.read(q,ys),_)
      L.frame(s,q,own,p,tuple,xs,ys,at,H.accepted(q,safe))
