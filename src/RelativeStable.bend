import Base
import ./CloneStable.bend as C
import ./ImageTypeRule.bend as X
import ./MemoStable.bend as K
import ./Semantics.bend as S
import ./RelativeRule.bend as Q
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./StorageRule.bend as R

# A link query writes only the two memo columns. The kinds that a scan
# reads and the row count therefore survive every child query.
def child(+sub: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> R.Child():
  +ys => +k => Q.run(sub,own,p,False{},xs,ys,D.At{k})

def fields(+s: S.Schedule,+own: Bool,+p: S.Policy,+tuple: Bool,+xs: List<&2,List<&2,Nat>>) -> R.Fields():
  +ys => +at => Q.run(s,own,p,tuple,xs,ys,at)

def update(+q: H.Probe,own: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,safe: {H.observable(q) == True{} : Bool}) ->
  {H.read(q,Q.changed(own,ys,i,b)) == H.read(q,ys) : Nat}:
  match own:
    case True{}: K.update(q,ys,i,10n,b,safe,K.owned())
    case False{}: K.update(q,ys,i,8n,b,safe,K.pooled())

def commit(+q: H.Probe,+old: Nat,+own: Bool,+i: Nat,+r: X.Reply,safe: {H.observable(q) == True{} : Bool},
           held: C.Held(q,old,r)) -> C.Held(q,old,Q.commit(own,i,r)):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{+b,+ys}:
      +out = Q.changed(own,ys,i,b)
      C.pick(q,old,Nat.is_lt(i,S.rows(ys)),X.Flagged{b,out},X.Failed{},
        Equal.trans(Nat,H.read(q,out),H.read(q,ys),old,update(q,own,ys,i,b,safe),held),Unit{})

def Child(+q: H.Probe,child: R.Child()) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> C.Held(q,H.read(q,ys),child(ys,i))

def Fields(+q: H.Probe,fields: R.Fields()) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> C.Held(q,H.read(q,ys),fields(ys,at))

def Scan(+q: H.Probe,fields: @+tuple: Bool -> R.Fields()) -> Type:
  @+tuple: Bool -> @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> C.Held(q,H.read(q,ys),fields(tuple,ys,at))

def scan(+s: S.Schedule,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> @+tuple: Bool -> R.Fields():
  +tuple => fields(s,own,p,tuple,xs)

def choose(+q: H.Probe,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           +sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,
           ih: Child(q,child(sub,own,p,xs)),walk: Scan(q,scan(S.Visit{sub,tail},own,p,xs))) ->
  C.Held(q,H.read(q,ys),Q.choose(own,xs,ys,row,child(sub,own,p,xs),scan(S.Visit{sub,tail},own,p,xs))):
  +old = H.read(q,ys)
  +k = S.cell(row,0n)
  +key = S.cell(row,1n)
  +at = R.first(xs,row)
  +t = Nat.is_eq(k,13n)
  +no : X.Reply = X.Flagged{False{},ys}
  +a : X.Reply = X.Flagged{Q.link(own,row),ys}
  +item = Q.run(sub,own,p,False{},xs,ys,D.At{key})
  +rest = Q.run(S.Visit{sub,tail},own,p,t,xs,ys,at)
  +shut = R.closed(S.cell(row,9n),S.cell(row,2n))
  +c = Bool.pick(X.Reply,shut,item,no)
  C.pick(q,old,Nat.is_eq(k,7n),a,Bool.pick(X.Reply,Nat.is_eq(k,5n),c,rest),{==},
    C.pick(q,old,Nat.is_eq(k,5n),c,rest,C.pick(q,old,shut,item,no,ih(ys,key),{==}),walk(t,ys,at)))

def query(+q: H.Probe,+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +sub: S.Schedule,+tail: S.Schedule,safe: {H.observable(q) == True{} : Bool},
          ih: Child(q,child(sub,own,p,xs)),walk: Scan(q,scan(S.Visit{sub,tail},own,p,xs))) ->
  C.Held(q,H.read(q,ys),Q.query(own,p,xs,ys,i,child(sub,own,p,xs),scan(S.Visit{sub,tail},own,p,xs))):
  +old = H.read(q,ys)
  +r = Q.choose(own,xs,ys,S.row_at(ys,i),child(sub,own,p,xs),scan(S.Visit{sub,tail},own,p,xs))
  +v = X.select(ys,Q.lookup(own,ys,i),Q.commit(own,i,r))
  +ok = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i))
  C.pick(q,old,X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,ok,v,X.Failed{}),{==},
    C.pick(q,old,ok,v,X.Failed{},C.select(q,ys,Q.lookup(own,ys,i),Q.commit(own,i,r),
      commit(q,old,own,i,r,safe,choose(q,own,xs,ys,S.row_at(ys,i),sub,tail,p,ih,walk))),Unit{}))

def onward(+q: H.Probe,+old: Nat,+r: X.Reply,+row: List<&2,Nat>,+tail: S.Schedule,+own: Bool,+p: S.Policy,+tuple: Bool,
           +xs: List<&2,List<&2,Nat>>,held: C.Held(q,old,r),next: Fields(q,fields(tail,own,p,tuple,xs))) ->
  C.Held(q,old,Q.onward(r,row,fields(tail,own,p,tuple,xs))):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},zs}: held
    case X.Flagged{False{},+zs}:
      +at : D.Cursor = D.At{D.wide(row,6n)}
      %held : C.Held(q,_,Q.run(tail,own,p,tuple,xs,zs,at))
      next(zs,at)

def visit(+q: H.Probe,+own: Bool,+p: S.Policy,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
          +sub: S.Schedule,+tail: S.Schedule,ih: Child(q,child(sub,own,p,xs)),next: Fields(q,fields(tail,own,p,tuple,xs))) ->
  C.Held(q,H.read(q,ys),Q.visit(tuple,xs,ys,at,child(sub,own,p,xs,ys),fields(tail,own,p,tuple,xs))):
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: Unit{}
    case D.At{+j}:
      +old = H.read(q,ys)
      +row = S.row_at(xs,j)
      +k = D.wide(row,10n)
      +item = Q.run(sub,own,p,False{},xs,ys,D.At{k})
      +skip : X.Reply = X.Flagged{False{},ys}
      +out = Bool.pick(X.Reply,Q.active(tuple,ys,row),item,skip)
      +later = Q.onward(out,row,fields(tail,own,p,tuple,xs))
      +ok = Nat.is_lt(j,S.rows(xs))
      C.pick(q,old,D.nonnegative(j),Bool.pick(X.Reply,ok,later,X.Failed{}),skip,
        C.pick(q,old,ok,later,X.Failed{},onward(q,old,out,row,tail,own,p,tuple,xs,
          C.pick(q,old,Q.active(tuple,ys,row),item,skip,ih(ys,k),{==}),next),Unit{}),{==})

def frame(+s: S.Schedule,+q: H.Probe,+own: Bool,+p: S.Policy,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +at: D.Cursor,+safe: {H.observable(q) == True{} : Bool}) ->
  C.Held(q,H.read(q,ys),Q.run(s,own,p,tuple,xs,ys,at)):
  match s at:
    case S.Query{S.Visit{+sub,+tail}} D.At{+i}:
      query(q,own,p,xs,ys,i,sub,tail,safe,+zs => +k => frame(sub,q,own,p,False{},xs,zs,D.At{k},safe),
        +t => +zs => +j => frame(S.Visit{sub,tail},q,own,p,t,xs,zs,j,safe))
    case S.Visit{+sub,+tail} +cursor:
      visit(q,own,p,tuple,xs,ys,cursor,sub,tail,+zs => +k => frame(sub,q,own,p,False{},xs,zs,D.At{k},safe),
        +zs => +j => frame(tail,q,own,p,tuple,xs,zs,j,safe))
    case S.Query{S.Visit{_,_}} D.Outside{}: Unit{}
    case S.Query{S.Visit{_,_}} D.NoFields{}: Unit{}
    case S.Query{S.Query{_}} _: Unit{}
    case S.Query{S.NoChild{}} _: Unit{}
    case S.Query{S.Exhausted{}} _: Unit{}
    case S.NoChild{} _: Unit{}
    case S.Exhausted{} _: Unit{}

# A skipped reference still has a rank, because the rank ignores tuples.
def narrower(+a: Bool,+b: Bool,+key: Bool,ok: {Bool.pick(Bool,a,key,True{}) == True{} : Bool}) ->
  {Bool.pick(Bool,Bool.and(a,b),key,True{}) == True{} : Bool}:
  match a b:
    case True{} True{}: ok
    case True{} False{}: {==}
    case False{} _: {==}
