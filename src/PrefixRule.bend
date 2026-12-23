import Base
import ./Bits.bend as B
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D

# The prefix cache keeps code 2 for true and code 1 for false in bits
# 14 and 15 of the memo word. A matching nonzero code always wins.
def lookup(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Maybe<&2,D.Class>:
  +bits = M.bits(ys,i)
  D.cached(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(B.high(14n,bits)),B.odd(B.high(15n,bits)))

def changed(ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool) -> List<&2,List<&2,Nat>>:
  I.replace(M.clean(ys,i,B.low(32n,i)),i,14n,X.code(b))

def commit(+i: Nat,r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{+b,+ys}:
      Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),X.Flagged{b,changed(ys,i,b)},X.Failed{})

def Child() -> Type:
  @+ys: List<&2,List<&2,Nat>> -> X.Reply

def Fields() -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> X.Reply

def negate(r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{b,ys}: X.Flagged{Bool.not(b),ys}

# A member of size class one that is not an image has a variable prefix.
# The image query runs on the rows returned by the size query.
def framed(p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat,r: D.Reply) -> X.Reply:
  match r:
    case D.Failed{}: X.Failed{}
    case D.Sized{D.Class1{},ys}: negate(X.run(p,xs,ys,k))
    case D.Sized{_,ys}: X.Flagged{False{},ys}

# The recursive query runs only when the direct test failed, on the
# rows returned by the last query actually executed.
def either(r: X.Reply,rest: Child()) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{True{},ys}: X.Flagged{True{},ys}
    case X.Flagged{False{},ys}: rest(ys)

# A hit ends the scan before the next link is read.
def visit(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: D.Cursor,
          child: @+ys: List<&2,List<&2,Nat>> -> @+k: Nat -> X.Reply,rest: Fields()) -> X.Reply:
  match at:
    case D.NoFields{}: X.Flagged{False{},ys}
    case D.Outside{}: X.Failed{}
    case D.At{+j}:
      +row = S.row_at(xs,j)
      +k = D.wide(row,10n)
      next = Bool.pick(X.Reply,D.active(row),
        either(framed(p,xs,k,X.classify(xs,ys,k,p)),+zs => child(zs,k)),X.Flagged{False{},ys})
      Bool.pick(X.Reply,D.nonnegative(j),
        Bool.pick(X.Reply,Nat.is_lt(j,S.rows(xs)),either(next,+zs => rest(zs,D.At{D.wide(row,6n)})),X.Failed{}),
        X.Flagged{False{},ys})

# Neither a struct nor an enum tests the sign of its declaration.
def first(+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> D.Cursor:
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  Bool.pick(D.Cursor,Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n)),
    Bool.pick(D.Cursor,Nat.is_lt(d,S.rows(xs)),D.At{D.wide(S.row_at(xs,d),4n)},D.Outside{}),D.NoFields{})

# A record whose declaration is marked as a root keeps its components
# in place, so it never has a variable prefix of its own.
def owned(+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,+rest: X.Reply,+ys: List<&2,List<&2,Nat>>) -> X.Reply:
  +d = S.cell(row,3n)
  Bool.pick(X.Reply,Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(d)),
    Bool.pick(X.Reply,Nat.is_lt(d,S.rows(xs)),
      Bool.pick(X.Reply,D.root(S.row_at(xs,d)),X.Flagged{False{},ys},rest),X.Failed{}),rest)

def after(+xs: List<&2,List<&2,Nat>>,+i: Nat,r: D.Reply,fields: Fields()) -> X.Reply:
  match r:
    case D.Failed{}: X.Failed{}
    case D.Sized{D.Class2{},+ys}:
      +row = S.row_at(ys,i)
      Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),owned(xs,row,fields(ys,first(xs,row)),ys),X.Failed{})
    case D.Sized{_,ys}: X.Flagged{False{},ys}

def query(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,fields: Fields()) -> X.Reply:
  Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},
    Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),
      X.select(ys,lookup(ys,i),commit(i,after(xs,i,X.classify(xs,ys,i,p),fields))),X.Failed{}))

# The first field and every later field descend through the same visit.
def run(plan: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> X.Reply:
  match plan at:
    case S.Query{S.Visit{+sub,+tail}} D.At{+i}:
      query(p,xs,ys,i,+zs => +j => run(S.Visit{sub,tail},p,xs,zs,j))
    case S.Visit{sub,tail} +cursor:
      visit(p,xs,ys,cursor,+zs => +k => run(sub,p,xs,zs,D.At{k}),+zs => +j => run(tail,p,xs,zs,j))
    case _ _: X.Failed{}

def plan(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Schedule:
  S.schedule(1n+S.rows(ys),1n+S.rows(xs))

def result(p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  X.value(xs,run(plan(xs,ys),p,xs,ys,D.At{i}))
