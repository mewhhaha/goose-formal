import Base
import ./ImageTypeRule.bend as X
import ./FrameCache.bend as F
import ./RegionCache.bend as C
import ./RegionGraph.bend as A
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./TailGraph.bend as H
import ./TailRule.bend as T

# The four field loops. A root sums the components of its owner. A record
# starts from its checked size and exchanges each field's size for its
# frame. A tuple sums its items and an enum takes its largest payload.
type Group is Data:
  Owner{}
  Record{}
  Items{}
  Payloads{}

def Rest() -> Type:
  @+store: List<&2,List<&2,Nat>> -> @+cursor: D.Cursor -> @+acc: Nat -> C.Reply

def Child() -> Type:
  @+store: List<&2,List<&2,Nat>> -> @+key: Nat -> C.Reply

def Fields() -> Type:
  @+g: Group -> Rest()

# Only the declared fields of a struct can be padding.
def active(g: Group,row: List<&2,Nat>) -> Bool:
  match g:
    case Owner{}: D.active(row)
    case Record{}: D.active(row)
    case Items{}: True{}
    case Payloads{}: True{}

def plus(+p: S.Policy,a: Nat,b: Nat,+ys: List<&2,List<&2,Nat>>) -> C.Reply:
  R.add(S.calculate(S.Plus{},False{},p,S.word(a),S.word(b)),ys)

def add(+p: S.Policy,+acc: Nat,r: C.Reply) -> C.Reply:
  match r:
    case C.Failed{}: C.Failed{}
    case C.Width{n,+ys}: plus(p,acc,n,ys)

# An encoded integer has no size. A root reserves its widest encoding.
def encoded(+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,0n),3n),Nat.is_eq(S.cell(row,10n),1n))

def component(+ys: List<&2,List<&2,Nat>>,+k: Nat,+child: C.Reply) -> C.Reply:
  +ok = Nat.is_lt(k,S.rows(ys))
  Bool.pick(C.Reply,D.nonnegative(k),
    Bool.pick(C.Reply,ok,Bool.pick(C.Reply,encoded(S.row_at(ys,k)),C.Width{10n,ys},child),C.Failed{}),child)

# The checked size comes from the table that the child returned.
def exchange(+p: S.Policy,+k: Nat,+acc: Nat,r: C.Reply) -> C.Reply:
  match r:
    case C.Failed{}: C.Failed{}
    case C.Width{n,+ys}:
      Bool.pick(C.Reply,Nat.is_lt(k,S.rows(ys)),
        add(p,acc,R.add(S.calculate(S.Minus{},False{},p,S.word(n),S.word(S.cell(S.row_at(ys,k),7n))),ys)),C.Failed{})

# A reference or an encoded integer in a tuple takes one pointer.
def pointer(+row: List<&2,Nat>) -> Bool:
  Bool.or(Nat.is_eq(S.cell(row,0n),7n),Bool.and(Nat.is_eq(S.cell(row,0n),3n),Nat.is_ne(S.cell(row,10n),0n)))

def item(+p: S.Policy,+ys: List<&2,List<&2,Nat>>,+k: Nat,+acc: Nat,child: C.Reply) -> C.Reply:
  Bool.pick(C.Reply,Nat.is_lt(k,S.rows(ys)),
    Bool.pick(C.Reply,pointer(S.row_at(ys,k)),plus(p,acc,8n,ys),add(p,acc,child)),C.Failed{})

def largest(+acc: Nat,r: C.Reply) -> C.Reply:
  match r:
    case C.Failed{}: C.Failed{}
    case C.Width{+n,ys}: C.Width{R.maximum(acc,n),ys}

def combine(+p: S.Policy,g: Group,+ys: List<&2,List<&2,Nat>>,+k: Nat,+acc: Nat,child: C.Reply) -> C.Reply:
  match g:
    case Owner{}: add(p,acc,component(ys,k,child))
    case Record{}: exchange(p,k,acc,child)
    case Items{}: item(p,ys,k,acc,child)
    case Payloads{}: largest(acc,child)

def visit(+p: S.Policy,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: D.Cursor,+acc: Nat,
          child: @+key: Nat -> C.Reply,rest: Rest()) -> C.Reply:
  match at:
    case D.NoFields{}: C.Width{acc,ys}
    case D.Outside{}: C.Failed{}
    case D.At{+j}:
      +row = S.row_at(xs,j)
      +k = D.wide(row,10n)
      next = Bool.pick(C.Reply,active(g,row),combine(p,g,ys,k,acc,child(k)),C.Width{acc,ys})
      Bool.pick(C.Reply,D.nonnegative(j),
        Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),R.onward(next,row,rest),C.Failed{}),C.Width{acc,ys})

# The first field of a declaration that has to exist.
def declared(+xs: List<&2,List<&2,Nat>>,+d: Nat) -> D.Cursor:
  Bool.pick(D.Cursor,Nat.is_lt(d,S.rows(xs)),D.At{D.wide(S.row_at(xs,d),4n)},D.Outside{})

# The checked program first tests the condition of each nested query on the
# rows that it receives. The plain program never fails there.
def allow(check: T.Mode,ok: Bool,+r: C.Reply) -> C.Reply:
  Bool.pick(C.Reply,T.strict(check),Bool.pick(C.Reply,ok,r,C.Failed{}),r)

def imaged(+check: T.Mode,+xs: T.Rows(),+ys: T.Rows(),+i: Nat) -> X.Reply:
  T.allow(check,A.call(xs,ys,i),X.run(T.policy(check),xs,ys,i))

def tailed(+check: T.Mode,+xs: T.Rows(),+ys: T.Rows(),+i: Nat) -> X.Reply:
  T.allow(check,H.allowed(xs,ys,i),T.run(1n+S.rows(ys),check,xs,ys,i))

def width(+check: T.Mode,+xs: T.Rows(),+ys: T.Rows(),+i: Nat) -> C.Reply:
  allow(check,A.allowed(xs,ys,i),R.run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),T.policy(check),1n,xs,ys,D.At{i},0n))

# An enum adds its tag, and a pointer when it owns a region.
def region(+p: S.Policy,+n: Nat,r: C.Reply) -> C.Reply:
  match r:
    case C.Failed{}: C.Failed{}
    case C.Width{+w,+ys}: Bool.pick(C.Reply,Cmp.is_gt(Z.compare(w,0n)),plus(p,n,8n,ys),C.Width{n,ys})

def tagged(+check: T.Mode,+xs: List<&2,List<&2,Nat>>,+i: Nat,r: C.Reply) -> C.Reply:
  match r:
    case C.Failed{}: C.Failed{}
    case C.Width{+n,+ys}: region(T.policy(check),n,width(check,xs,ys,i))

def payload(+check: T.Mode,+xs: List<&2,List<&2,Nat>>,+i: Nat,r: C.Reply) -> C.Reply:
  match r:
    case C.Failed{}: C.Failed{}
    case C.Width{+n,+ys}:
      Bool.pick(C.Reply,Nat.is_lt(i,S.rows(ys)),
        tagged(check,xs,i,plus(T.policy(check),S.cell(S.row_at(ys,i),11n),n,ys)),C.Failed{})

type Decision is Data:
  Fixed{size: Nat}
  Fold{group: Group, first: D.Cursor, seed: Nat}

def decide(+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Decision:
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +size = S.cell(row,7n)
  Bool.pick(Decision,Bool.and(Nat.is_eq(k,8n),D.nonnegative(d)),Fold{Record{},declared(xs,d),size},
    Bool.pick(Decision,Nat.is_eq(k,13n),Fold{Items{},D.At{S.cell(row,4n)},0n},
      Bool.pick(Decision,Bool.and(Nat.is_eq(k,9n),D.nonnegative(d)),Fold{Payloads{},declared(xs,d),0n},Fixed{size})))

def finish(+check: T.Mode,+xs: List<&2,List<&2,Nat>>,+i: Nat,g: Group,r: C.Reply) -> C.Reply:
  match g:
    case Owner{}: r
    case Record{}: r
    case Items{}: r
    case Payloads{}: payload(check,xs,i,r)

def aggregate(+check: T.Mode,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+i: Nat,
              plan: Decision,fields: Fields()) -> C.Reply:
  match plan:
    case Fixed{n}: C.Width{n,ys}
    case Fold{+g,first,seed}: finish(check,xs,i,g,fields(g,ys,first,seed))

# A relative tail replaces the whole record by a length and its last field.
def tail(+check: T.Mode,+xs: List<&2,List<&2,Nat>>,+i: Nat,r: X.Reply,child: Child(),fields: Fields()) -> C.Reply:
  match r:
    case X.Failed{}: C.Failed{}
    case X.Flagged{True{},+ys}:
      +t = S.cell(S.row_at(ys,i),16n)
      Bool.pick(C.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),Nat.is_lt(t,S.rows(xs))),
        add(T.policy(check),8n,child(ys,D.wide(S.row_at(xs,t),10n))),C.Failed{})
    case X.Flagged{False{},+ys}:
      Bool.pick(C.Reply,Nat.is_lt(i,S.rows(ys)),aggregate(check,xs,ys,i,decide(xs,S.row_at(ys,i)),fields),C.Failed{})

# Whether the type is a root owner, once its declaration is known to exist.
def root(+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Maybe<&2,Bool>:
  +d = S.cell(row,3n)
  Bool.pick(Maybe<&2,Bool>,Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(d)),
    Bool.pick(Maybe<&2,Bool>,Nat.is_lt(d,S.rows(xs)),Some{D.root(S.row_at(xs,d))},None{}),Some{False{}})

def owner(+check: T.Mode,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,q: Maybe<&2,Bool>,
          child: Child(),fields: Fields()) -> C.Reply:
  match q:
    case None{}: C.Failed{}
    case Some{True{}}: fields(Owner{},ys,declared(xs,S.cell(S.row_at(ys,i),3n)),0n)
    case Some{False{}}: tail(check,xs,i,tailed(check,xs,ys,i),child,fields)

def choose(+check: T.Mode,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           child: Child(),fields: Fields()) -> C.Reply:
  Bool.pick(C.Reply,Nat.is_lt(i,S.rows(ys)),owner(check,xs,ys,i,root(xs,S.row_at(ys,i)),child,fields),C.Failed{})

def self(+check: T.Mode,+xs: List<&2,List<&2,Nat>>,+i: Nat,r: X.Reply,child: Child(),fields: Fields()) -> C.Reply:
  match r:
    case X.Failed{}: C.Failed{}
    case X.Flagged{True{},ys}: C.Width{32n,ys}
    case X.Flagged{False{},+ys}: choose(check,xs,ys,i,child,fields)

# An image and a self-relative run have fixed frames of 24 and 32 bytes.
def image(+check: T.Mode,+xs: List<&2,List<&2,Nat>>,+i: Nat,r: X.Reply,child: Child(),fields: Fields()) -> C.Reply:
  match r:
    case X.Failed{}: C.Failed{}
    case X.Flagged{True{},ys}: C.Width{24n,ys}
    case X.Flagged{False{},+ys}: self(check,xs,i,T.self(check,xs,ys,i),child,fields)

# The answer is stored at the low 31 bits of the type.
def query(+check: T.Mode,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          child: Child(),fields: Fields()) -> C.Reply:
  F.query(T.policy(check),ys,i,allow(check,K.small(i),image(check,xs,i,imaged(check,xs,ys,i),child,fields)))

def run(plan: S.Schedule,+check: T.Mode,+g: Group,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        at: D.Cursor,acc: Nat) -> C.Reply:
  match plan at:
    case S.Query{S.Visit{+sub,+rest}} D.At{+i}:
      query(check,xs,ys,i,+zs => +k => run(sub,check,Owner{},xs,zs,D.At{k},0n),
        +h => +zs => +j => +a => run(S.Visit{sub,rest},check,h,xs,zs,j,a))
    case S.Visit{sub,rest} +cursor:
      visit(T.policy(check),g,xs,ys,cursor,acc,+k => run(sub,check,Owner{},xs,ys,D.At{k},0n),
        +zs => +j => +a => run(rest,check,g,xs,zs,j,a))
    case _ _: C.Failed{}

def result(+check: T.Mode,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  C.value(xs,run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),check,Owner{},xs,ys,D.At{i},0n))
