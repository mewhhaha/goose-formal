import Base
import ./Bits.bend as B
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D

# The storage cache keeps code 2 for true and code 1 for false in bits
# 12 and 13 of the memo word. A matching nonzero code always wins.
def lookup(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Maybe<&2,D.Class>:
  +bits = M.bits(ys,i)
  D.cached(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(B.high(12n,bits)),B.odd(B.high(13n,bits)))

def changed(ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool) -> List<&2,List<&2,Nat>>:
  I.replace(M.clean(ys,i,B.low(32n,i)),i,12n,X.code(b))

def commit(+i: Nat,r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{+b,+ys}:
      Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),X.Flagged{b,changed(ys,i,b)},X.Failed{})

# A fixed array, or a limited one with a count, has the storage of its
# element. An open or owning array never has fixed storage.
def closed(+a: Nat,count: Nat) -> Bool:
  Bool.or(Nat.is_eq(a,0n),Bool.and(Nat.is_eq(a,2n),D.nonnegative(count)))

def variable(k: Nat,flags: Nat) -> Bool:
  Bool.and(Nat.is_eq(k,9n),Nat.is_ne(B.single(31n,flags),0n))

# Records and variants name a declaration whose first field is an i32
# link. A tuple stores its first field directly as an i64.
def first(xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> D.Cursor:
  +k = S.cell(row,0n)
  Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{S.cell(row,4n)},D.first(xs,k,S.cell(row,3n)))

def Child() -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+k: Nat -> X.Reply

def Fields() -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> X.Reply

# A child without fixed storage ends the scan before the next link.
def onward(r: X.Reply,row: List<&2,Nat>,rest: Fields()) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{False{},zs}: X.Flagged{False{},zs}
    case X.Flagged{True{},zs}: rest(zs,D.At{D.wide(row,6n)})

def visit(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: D.Cursor,
          child: @+k: Nat -> X.Reply,rest: Fields()) -> X.Reply:
  match at:
    case D.NoFields{}: X.Flagged{True{},ys}
    case D.Outside{}: X.Failed{}
    case D.At{+j}:
      +row = S.row_at(xs,j)
      next = Bool.pick(X.Reply,D.active(row),child(D.wide(row,10n)),X.Flagged{True{},ys})
      Bool.pick(X.Reply,D.nonnegative(j),
        Bool.pick(X.Reply,Nat.is_lt(j,S.rows(xs)),onward(next,row,rest),X.Failed{}),X.Flagged{True{},ys})

def choose(xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           child: Child(),fields: Fields()) -> X.Reply:
  +k = S.cell(row,0n)
  Bool.pick(X.Reply,Nat.is_eq(k,3n),X.Flagged{Nat.is_eq(S.cell(row,10n),0n),ys},
    Bool.pick(X.Reply,Nat.is_eq(k,7n),X.Flagged{Nat.is_ne(S.cell(row,11n),0n),ys},
      Bool.pick(X.Reply,Nat.is_eq(k,5n),
        Bool.pick(X.Reply,closed(S.cell(row,9n),S.cell(row,2n)),child(ys,S.cell(row,1n)),X.Flagged{False{},ys}),
        Bool.pick(X.Reply,variable(k,S.cell(row,5n)),X.Flagged{False{},ys},fields(ys,first(xs,row))))))

def query(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          child: Child(),fields: Fields()) -> X.Reply:
  Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{True{},ys},
    Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),
      X.select(ys,lookup(ys,i),commit(i,choose(xs,ys,S.row_at(ys,i),child,fields))),X.Failed{}))

# An array element and the first field descend through the same visit.
def run(plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> X.Reply:
  match plan at:
    case S.Query{S.Visit{+sub,+tail}} D.At{+i}:
      query(p,xs,ys,i,+zs => +k => run(sub,p,xs,zs,D.At{k}),+zs => +j => run(S.Visit{sub,tail},p,xs,zs,j))
    case S.Visit{sub,tail} +cursor:
      visit(xs,ys,cursor,+k => run(sub,p,xs,ys,D.At{k}),+zs => +j => run(tail,p,xs,zs,j))
    case _ _: X.Failed{}

def plan(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Schedule:
  S.schedule(1n+S.rows(ys),1n+S.rows(xs))

def result(p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  X.value(xs,run(plan(xs,ys),p,xs,ys,D.At{i}))
