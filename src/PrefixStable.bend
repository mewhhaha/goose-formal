import Base
import ./CloneStable.bend as C
import ./ImageTypeRule.bend as X
import ./PrefixRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as H

# A prefix query only writes the two memo columns, and so do the size
# and image queries it runs. Every other cell and the row count
# survive it. This holds at any schedule and policy.
def fields(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> R.Fields():
  +ys => +at => R.run(s,p,xs,ys,at)

def child(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat) -> R.Child():
  +ys => R.run(s,p,xs,ys,D.At{k})

def commit(+q: H.Probe,+old: Nat,+i: Nat,+r: X.Reply,safe: {H.stable(q) == True{} : Bool},
           held: C.Held(q,old,r)) -> C.Held(q,old,R.commit(i,r)):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{+b,+ys}:
      +out = R.changed(ys,i,b)
      C.pick(q,old,Nat.is_lt(i,S.rows(ys)),X.Flagged{b,out},X.Failed{},
        Equal.trans(Nat,H.read(q,out),H.read(q,ys),old,C.update(q,ys,i,14n,b,safe),held),Unit{})

def classified(+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
               safe: {H.stable(q) == True{} : Bool}) -> H.Held(q,H.read(q,ys),X.classify(xs,ys,i,p)):
  H.frame(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),q,p,xs,ys,D.At{i},D.Class0{},safe)

def sized(+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+c: D.Class,
          +zs: List<&2,List<&2,Nat>>,done: {X.classify(xs,ys,i,p) == D.Sized{c,zs} : D.Reply},
          safe: {H.stable(q) == True{} : Bool}) -> {H.read(q,zs) == H.read(q,ys) : Nat}:
  %done : H.Held(q,H.read(q,ys),_)
  classified(q,p,xs,ys,i,safe)

def Fields(+q: H.Probe,fields: R.Fields()) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> C.Held(q,H.read(q,ys),fields(ys,at))

def Child(+q: H.Probe,child: R.Child()) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> C.Held(q,H.read(q,ys),child(ys))

def negate(+q: H.Probe,+old: Nat,+r: X.Reply,held: C.Held(q,old,r)) -> C.Held(q,old,R.negate(r)):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{b,ys}: held

def framed(+q: H.Probe,+old: Nat,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat,+r: D.Reply,
           safe: {H.stable(q) == True{} : Bool},held: H.Held(q,old,r)) -> C.Held(q,old,R.framed(p,xs,k,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{D.Class0{},ys}: held
    case D.Sized{D.Class2{},ys}: held
    case D.Sized{D.Class1{},+ys}:
      %held : C.Held(q,_,R.negate(X.run(p,xs,ys,k)))
      negate(q,H.read(q,ys),X.run(p,xs,ys,k),C.observe(q,p,xs,ys,k,safe))

def either(+q: H.Probe,+old: Nat,+r: X.Reply,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat,
           held: C.Held(q,old,r),next: Child(q,child(s,p,xs,k))) -> C.Held(q,old,R.either(r,child(s,p,xs,k))):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},ys}: held
    case X.Flagged{False{},+ys}:
      %held : C.Held(q,_,R.run(s,p,xs,ys,D.At{k}))
      next(ys)

def visit(+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,
          +sub: S.Schedule,+tail: S.Schedule,+safe: {H.stable(q) == True{} : Bool},
          ih: Fields(q,fields(sub,p,xs)),next: Fields(q,fields(tail,p,xs))) ->
  C.Held(q,H.read(q,ys),R.visit(p,xs,ys,at,+zs => +k => R.run(sub,p,xs,zs,D.At{k}),fields(tail,p,xs))):
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: Unit{}
    case D.At{+j}:
      +old = H.read(q,ys)
      +row = S.row_at(xs,j)
      +k = D.wide(row,10n)
      +l = D.wide(row,6n)
      +r = X.classify(xs,ys,k,p)
      +first = R.framed(p,xs,k,r)
      +item = R.either(first,child(sub,p,xs,k))
      +skip : X.Reply = X.Flagged{False{},ys}
      +out = Bool.pick(X.Reply,D.active(row),item,skip)
      +later = R.either(out,child(tail,p,xs,l))
      +ok = Nat.is_lt(j,S.rows(xs))
      C.pick(q,old,D.nonnegative(j),Bool.pick(X.Reply,ok,later,X.Failed{}),skip,
        C.pick(q,old,ok,later,X.Failed{},either(q,old,out,tail,p,xs,l,
          C.pick(q,old,D.active(row),item,skip,
            either(q,old,first,sub,p,xs,k,framed(q,old,p,xs,k,r,safe,classified(q,p,xs,ys,k,safe)),
              +zs => ih(zs,D.At{k})),{==}),
          +zs => next(zs,D.At{l})),Unit{}),{==})

def owned(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+live: Bool,+active: Bool,+inside: Bool,+root: Bool,+r: X.Reply,
          held: C.Held(q,H.read(q,ys),r)) ->
  C.Held(q,H.read(q,ys),Bool.pick(X.Reply,live,Bool.pick(X.Reply,active,Bool.pick(X.Reply,inside,
    Bool.pick(X.Reply,root,X.Flagged{False{},ys},r),X.Failed{}),r),X.Failed{})):
  match live active inside root:
    case False{} _ _ _: Unit{}
    case True{} False{} _ _: held
    case True{} True{} False{} _: Unit{}
    case True{} True{} True{} True{}: {==}
    case True{} True{} True{} False{}: held

def after(+q: H.Probe,+old: Nat,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,
          +s: S.Schedule,held: H.Held(q,old,r),walk: Fields(q,fields(s,p,xs))) ->
  C.Held(q,old,R.after(xs,i,r,fields(s,p,xs))):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{D.Class0{},ys}: held
    case D.Sized{D.Class1{},ys}: held
    case D.Sized{D.Class2{},+ys}:
      +row = S.row_at(ys,i)
      +d = S.cell(row,3n)
      +rest = R.run(s,p,xs,ys,R.first(xs,row))
      %held : C.Held(q,_,Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),R.owned(xs,row,rest,ys),X.Failed{}))
      owned(q,ys,Nat.is_lt(i,S.rows(ys)),Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(d)),
        Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)),rest,walk(ys,R.first(xs,row)))

def query(+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +s: S.Schedule,+safe: {H.stable(q) == True{} : Bool},walk: Fields(q,fields(s,p,xs))) ->
  C.Held(q,H.read(q,ys),R.query(p,xs,ys,i,fields(s,p,xs))):
  +old = H.read(q,ys)
  +c = X.classify(xs,ys,i,p)
  +r = R.after(xs,i,c,fields(s,p,xs))
  +v = X.select(ys,R.lookup(ys,i),R.commit(i,r))
  +ok = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i))
  C.pick(q,old,X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,ok,v,X.Failed{}),{==},
    C.pick(q,old,ok,v,X.Failed{},C.select(q,ys,R.lookup(ys,i),R.commit(i,r),
      commit(q,old,i,r,safe,after(q,old,p,xs,i,c,s,classified(q,p,xs,ys,i,safe),walk))),Unit{}))

def frame(+s: S.Schedule,+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +at: D.Cursor,+safe: {H.stable(q) == True{} : Bool}) ->
  C.Held(q,H.read(q,ys),R.run(s,p,xs,ys,at)):
  match s at:
    case S.Query{S.Visit{+sub,+tail}} D.At{+i}:
      query(q,p,xs,ys,i,S.Visit{sub,tail},safe,+zs => +j => frame(S.Visit{sub,tail},q,p,xs,zs,j,safe))
    case S.Visit{+sub,+tail} +cursor:
      visit(q,p,xs,ys,cursor,sub,tail,safe,+zs => +j => frame(sub,q,p,xs,zs,j,safe),
        +zs => +j => frame(tail,q,p,xs,zs,j,safe))
    case S.Query{S.Visit{_,_}} D.Outside{}: Unit{}
    case S.Query{S.Visit{_,_}} D.NoFields{}: Unit{}
    case S.Query{S.Query{_}} _: Unit{}
    case S.Query{S.NoChild{}} _: Unit{}
    case S.Query{S.Exhausted{}} _: Unit{}
    case S.NoChild{} _: Unit{}
    case S.Exhausted{} _: Unit{}

# Name one step of a visit, so that later facts can quote it unevaluated.
type Change is Data:
  Size{p: S.Policy,k: Nat}
  Test{p: S.Policy,k: Nat}
  Member{s: S.Schedule,p: S.Policy,k: Nat}

def resized(r: D.Reply) -> X.Reply:
  match r:
    case D.Failed{}: X.Failed{}
    case D.Sized{_,ys}: X.Flagged{False{},ys}

def reply(op: Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> X.Reply:
  match op:
    case Size{p,k}: resized(X.classify(xs,ys,k,p))
    case Test{+p,+k}: R.framed(p,xs,k,X.classify(xs,ys,k,p))
    case Member{+s,+p,+k}: R.either(R.framed(p,xs,k,X.classify(xs,ys,k,p)),child(s,p,xs,k))

def measured(+q: H.Probe,+old: Nat,+r: D.Reply,held: H.Held(q,old,r)) -> C.Held(q,old,resized(r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{_,ys}: held

def Done(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>,op: Change,b: Bool) -> Data:
  {reply(op,xs,ys) == X.Flagged{b,zs} : X.Reply}

def holds(+op: Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+q: H.Probe,
          +safe: {H.stable(q) == True{} : Bool}) -> C.Held(q,H.read(q,ys),reply(op,xs,ys)):
  match op:
    case Size{+p,+k}: measured(q,H.read(q,ys),X.classify(xs,ys,k,p),classified(q,p,xs,ys,k,safe))
    case Test{+p,+k}: framed(q,H.read(q,ys),p,xs,k,X.classify(xs,ys,k,p),safe,classified(q,p,xs,ys,k,safe))
    case Member{+s,+p,+k}:
      either(q,H.read(q,ys),R.framed(p,xs,k,X.classify(xs,ys,k,p)),s,p,xs,k,
        framed(q,H.read(q,ys),p,xs,k,X.classify(xs,ys,k,p),safe,classified(q,p,xs,ys,k,safe)),
        +zs => frame(s,q,p,xs,zs,D.At{k},safe))

def read(+op: Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
         +b: Bool,+q: H.Probe,same: Done(xs,ys,zs,op,b),safe: {H.stable(q) == True{} : Bool}) ->
  {H.read(q,zs) == H.read(q,ys) : Nat}:
  %same : C.Held(q,H.read(q,ys),_)
  holds(op,xs,ys,q,safe)
