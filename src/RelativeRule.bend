import Base
import ./Bits.bend as B
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageRule.bend as R

# Links relative to any owner use memo bits 8 and 9. Links relative to
# the value itself use bits 10 and 11. Code 2 is true and code 1 false.
def shift(own: Bool) -> Nat:
  Bool.pick(Nat,own,10n,8n)

def lookup(+own: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Maybe<&2,D.Class>:
  +old = B.high(shift(own),M.bits(ys,i))
  D.cached(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))

def changed(own: Bool,ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool) -> List<&2,List<&2,Nat>>:
  I.replace(M.clean(ys,i,B.low(32n,i)),i,shift(own),X.code(b))

def commit(+own: Bool,+i: Nat,r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{+b,+ys}:
      Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),X.Flagged{b,changed(own,ys,i,b)},X.Failed{})

# A reference is a relative link when it has a stored width. One into a
# pool is relative to that pool, so the narrower question excludes it.
def link(own: Bool,+row: List<&2,Nat>) -> Bool:
  Bool.and(D.nonnegative(S.cell(row,11n)),Bool.or(Bool.not(own),Bool.not(D.nonnegative(S.cell(row,13n)))))

def kind(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Nat:
  Bool.pick(Nat,X.outside(i,ys),0n,S.cell(S.row_at(ys,i),0n))

# A direct reference in a tuple has its own channel. Padding holds no
# value. Every other field, variant or item can contribute a link.
def active(tuple: Bool,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Bool:
  Bool.and(D.active(row),Bool.not(Bool.and(tuple,Nat.is_eq(kind(ys,D.wide(row,10n)),7n))))

# The first link ends the scan before the next field is loaded.
def onward(r: X.Reply,row: List<&2,Nat>,rest: R.Fields()) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{True{},zs}: X.Flagged{True{},zs}
    case X.Flagged{False{},zs}: rest(zs,D.At{D.wide(row,6n)})

def visit(+tuple: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: D.Cursor,
          child: @+k: Nat -> X.Reply,rest: R.Fields()) -> X.Reply:
  match at:
    case D.NoFields{}: X.Flagged{False{},ys}
    case D.Outside{}: X.Failed{}
    case D.At{+j}:
      +row = S.row_at(xs,j)
      next = Bool.pick(X.Reply,active(tuple,ys,row),child(D.wide(row,10n)),X.Flagged{False{},ys})
      Bool.pick(X.Reply,D.nonnegative(j),
        Bool.pick(X.Reply,Nat.is_lt(j,S.rows(xs)),onward(next,row,rest),X.Failed{}),X.Flagged{False{},ys})

def choose(+own: Bool,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
           child: R.Child(),fields: @+tuple: Bool -> R.Fields()) -> X.Reply:
  +k = S.cell(row,0n)
  Bool.pick(X.Reply,Nat.is_eq(k,7n),X.Flagged{link(own,row),ys},
    Bool.pick(X.Reply,Nat.is_eq(k,5n),
      Bool.pick(X.Reply,R.closed(S.cell(row,9n),S.cell(row,2n)),child(ys,S.cell(row,1n)),X.Flagged{False{},ys}),
      fields(Nat.is_eq(k,13n),ys,R.first(xs,row))))

def query(+own: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          child: R.Child(),fields: @+tuple: Bool -> R.Fields()) -> X.Reply:
  Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},
    Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),
      X.select(ys,lookup(own,ys,i),commit(own,i,choose(own,xs,ys,S.row_at(ys,i),child,fields))),X.Failed{}))

# The tuple bit belongs to the scan of one type. A child starts afresh.
def run(plan: S.Schedule,+own: Bool,+p: S.Policy,+tuple: Bool,+xs: List<&2,List<&2,Nat>>,
        +ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> X.Reply:
  match plan at:
    case S.Query{S.Visit{+sub,+tail}} D.At{+i}:
      query(own,p,xs,ys,i,+zs => +k => run(sub,own,p,False{},xs,zs,D.At{k}),
        +t => +zs => +j => run(S.Visit{sub,tail},own,p,t,xs,zs,j))
    case S.Visit{sub,tail} +cursor:
      visit(tuple,xs,ys,cursor,+k => run(sub,own,p,False{},xs,ys,D.At{k}),
        +zs => +j => run(tail,own,p,tuple,xs,zs,j))
    case _ _: X.Failed{}

def result(own: Bool,p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  X.value(xs,run(R.plan(xs,ys),own,p,False{},xs,ys,D.At{i}))
