import Base
import ./Bits.bend as B
import ./CloneDepth.bend as L
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D

# The two-bit clone cache is shared by every depth. A matching nonzero
# code wins even before the image test and the depth cutoff.
def lookup(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Maybe<&2,D.Class>:
  +bits = M.bits(ys,i)
  D.cached(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(B.high(18n,bits)),B.odd(B.high(19n,bits)))

def changed(ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool) -> List<&2,List<&2,Nat>>:
  I.replace(M.clean(ys,i,B.low(32n,i)),i,18n,X.code(b))

def commit(+i: Nat,+d: Nat,r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{+b,+ys}:
      Bool.pick(X.Reply,Nat.is_eq(d,0n),
        Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),X.Flagged{b,changed(ys,i,b)},X.Failed{}),X.Flagged{b,ys})

def increment(p: S.Policy,d: Nat,r: X.Reply) -> X.Reply:
  match p:
    case S.Exact{}: Bool.pick(X.Reply,L.safe(d),r,X.Failed{})
    case S.Modulo{_}: r

# Mode 0 is a struct, 1 an enum, 2 a tuple. Only struct padding
# bypasses the child query. The first tuple cursor is already i64.
def active(mode: Nat,row: List<&2,Nat>) -> Bool:
  Bool.or(Nat.is_ne(mode,0n),D.active(row))

def mode(+k: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_eq(k,8n),0n,Bool.pick(Nat,Nat.is_eq(k,9n),1n,2n))

def first(xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> D.Cursor:
  +k = S.cell(row,0n)
  Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{S.cell(row,4n)},D.first(xs,k,S.cell(row,3n)))

def container(+k: Nat,+d: Nat) -> Bool:
  Bool.or(Bool.and(Nat.is_eq(k,8n),D.nonnegative(d)),
    Bool.or(Bool.and(Nat.is_eq(k,9n),D.nonnegative(d)),Nat.is_eq(k,13n)))

def owner(+m: Nat) -> Bool:
  Bool.or(Nat.is_eq(m,3n),Nat.is_eq(m,4n))

def Child() -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+k: Nat -> @+next: Nat -> X.Reply

def Fields() -> Type:
  @+mode: Nat -> @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> X.Reply

def Rest() -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> X.Reply

# A true child exits immediately, without a successor load or another gate.
def onward(r: X.Reply,row: List<&2,Nat>,rest: Rest()) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{True{},zs}: X.Flagged{True{},zs}
    case X.Flagged{False{},zs}: rest(zs,D.At{D.wide(row,6n)})

def visit(+p: S.Policy,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: D.Cursor,
          +d: Nat,child: @+k: Nat -> @+next: Nat -> X.Reply,rest: Rest()) -> X.Reply:
  match at:
    case D.NoFields{}: X.Flagged{False{},ys}
    case D.Outside{}: X.Failed{}
    case D.At{+j}:
      +row = S.row_at(xs,j)
      next = Bool.pick(X.Reply,active(mode,row),increment(p,d,child(D.wide(row,10n),L.next(d))),X.Flagged{False{},ys})
      Bool.pick(X.Reply,D.nonnegative(j),
          Bool.pick(X.Reply,Nat.is_lt(j,S.rows(xs)),onward(next,row,rest),X.Failed{}),X.Flagged{False{},ys})

def array(p: S.Policy,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+d: Nat,child: Child()) -> X.Reply:
  Bool.pick(X.Reply,owner(S.cell(row,9n)),X.Flagged{True{},ys},
    increment(p,d,child(ys,S.cell(row,1n),L.next(d))))

def choose(p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +d: Nat,child: Child(),fields: Fields()) -> X.Reply:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),
    Bool.pick(X.Reply,Nat.is_eq(k,5n),array(p,ys,row,d,child),
      Bool.pick(X.Reply,container(k,S.cell(row,3n)),fields(mode(k),ys,first(xs,row)),X.Flagged{False{},ys})),X.Failed{})

# Every load after cc_image_type sees its returned receiver. Cutoff
# returns true immediately, while image success may publish at depth 0.
def after(p: S.Policy,xs: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,r: X.Reply,child: Child(),fields: Fields()) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{True{},ys}: commit(i,d,X.Flagged{True{},ys})
    case X.Flagged{False{},+ys}:
      Bool.pick(X.Reply,L.cut(d),X.Flagged{True{},ys},commit(i,d,choose(p,xs,ys,i,d,child,fields)))

def query(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +d: Nat,child: Child(),fields: Fields()) -> X.Reply:
  Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},
    Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),
      X.select(ys,lookup(ys,i),after(p,xs,i,d,X.run(p,xs,ys,i),child,fields)),X.Failed{}))

def sub(s: S.Schedule) -> S.Schedule:
  match s:
    case S.Visit{child,_}: child
    case _: S.NoChild{}

def run(plan: S.Schedule,+p: S.Policy,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        at: D.Cursor,+d: Nat) -> X.Reply:
  match plan at:
    case S.Query{S.Visit{+sub,+tail}} D.At{+i}:
      query(p,xs,ys,i,d,+zs => +k => +next => run(sub,p,1n,xs,zs,D.At{k},next),
        +m => +zs => +j => run(S.Visit{sub,tail},p,m,xs,zs,j,d))
    case S.Visit{sub,tail} +cursor:
      visit(p,mode,xs,ys,cursor,d,+k => +next => run(sub,p,1n,xs,ys,D.At{k},next),
        +zs => +j => run(tail,p,mode,xs,zs,j,d))
    case _ _: X.Failed{}

def plan(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Schedule:
  S.schedule(S.clone_budget(S.rows(ys)),1n+S.rows(xs))

def result(p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,d: Nat) -> S.Value:
  X.value(xs,run(plan(xs,ys),p,1n,xs,ys,D.At{i},d))
