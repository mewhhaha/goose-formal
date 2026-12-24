import Base
import ./Bits.bend as B
import ./GuardEntry.bend as E
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./RegionGraph.bend as A
import ./RegionRule.bend as W
import ./RelativeRule.bend as R
import ./RunRule.bend as U
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as L
import ./SizeClass.bend as D
import ./SizeGraph.bend as J
import ./StageRule.bend as K
import ./StorageGraph.bend as H
import ./StorageRule.bend as F

# The answer uses memo bits 24 and 25. Every nested query uses its own bits
# of the same rows, so each step continues with the rows it receives.
def lookup(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Maybe<&2,D.Class>:
  +old = B.high(24n,M.bits(ys,i))
  D.cached(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))

def changed(ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool) -> List<&2,List<&2,Nat>>:
  I.replace(M.clean(ys,i,B.low(32n,i)),i,24n,X.code(b))

def commit(+i: Nat,r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{+b,+ys}:
      Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),X.Flagged{b,changed(ys,i,b)},X.Failed{})

def Rows() -> Data:
  List<&2,List<&2,Nat>>

# A step that runs on the rows of the previous one, chosen by its answer.
def also(r: X.Reply,yes: @+zs: Rows() -> X.Reply,no: @+zs: Rows() -> X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{True{},zs}: yes(zs)
    case X.Flagged{False{},zs}: no(zs)

def keep(b: Bool) -> @+zs: Rows() -> X.Reply:
  +zs => X.Flagged{b,zs}

def flip(r: X.Reply) -> X.Reply:
  also(r,keep(False{}),keep(True{}))

# The checked program runs with exact integers. The plain one runs with
# the integers of its caller: exact ones or those of the machine.
type Mode is Data:
  Checked{}
  Plain{policy: S.Policy}

def strict(m: Mode) -> Bool:
  match m:
    case Checked{}: True{}
    case Plain{p}: False{}

def policy(m: Mode) -> S.Policy:
  match m:
    case Checked{}: S.Exact{}
    case Plain{p}: p

# A nested query of the checked program first tests its own condition on
# the rows that it receives. The plain program never fails there.
def allow(check: Mode,ok: Bool,+r: X.Reply) -> X.Reply:
  Bool.pick(X.Reply,strict(check),Bool.pick(X.Reply,ok,r,X.Failed{}),r)

def fixed(+check: Mode,+xs: Rows(),+ys: Rows(),+k: Nat) -> X.Reply:
  allow(check,H.allowed(xs,ys,k),F.run(F.plan(xs,ys),policy(check),xs,ys,D.At{k}))

def relative(+check: Mode,+xs: Rows(),+ys: Rows(),+k: Nat) -> X.Reply:
  allow(check,H.allowed(xs,ys,k),R.run(F.plan(xs,ys),True{},policy(check),False{},xs,ys,D.At{k}))

def zero(r: C.Reply) -> X.Reply:
  match r:
    case C.Failed{}: X.Failed{}
    case C.Width{w,zs}: X.Flagged{Nat.is_eq(w,0n),zs}

def width(+check: Mode,+xs: Rows(),+ys: Rows(),+k: Nat) -> X.Reply:
  allow(check,A.allowed(xs,ys,k),zero(W.run(F.plan(xs,ys),policy(check),1n,xs,ys,D.At{k},0n)))

def heavy(r: D.Reply) -> X.Reply:
  match r:
    case D.Failed{}: X.Failed{}
    case D.Sized{c,zs}: X.Flagged{Nat.is_eq(D.size(c),2n),zs}

def size(+check: Mode,+xs: Rows(),+ys: Rows(),+k: Nat) -> X.Reply:
  allow(check,J.allowed(xs,ys,k),heavy(X.classify(xs,ys,k,policy(check))))

# The condition of cc_self_run can fault, so it is a value here.
def admits(+xs: Rows(),+ys: Rows(),+k: Nat) -> S.Value:
  +row = S.row_at(ys,k)
  E.either(S.bit(Cmp.is_lt(Z.compare(k,0n))),E.both(S.bit(Nat.is_lt(k,S.rows(ys))),
    E.either(S.bit(Nat.is_ne(S.cell(row,0n),5n)),
      E.either(S.bit(Nat.is_ne(S.cell(row,9n),3n)),E.require(xs,ys,S.cell(row,1n))))))

def holds(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{True{}}}: True{}
    case _: False{}

def permit(v: S.Value,+r: X.Reply) -> X.Reply:
  Bool.pick(X.Reply,holds(v),r,X.Failed{})

def self(+check: Mode,+xs: Rows(),+ys: Rows(),+k: Nat) -> X.Reply:
  +r = U.run(policy(check),xs,ys,k)
  Bool.pick(X.Reply,strict(check),permit(admits(xs,ys,k),r),r)

# A prefix field needs fixed storage and must own no region.
def item(+check: Mode,+xs: Rows(),+ys: Rows(),+k: Nat) -> X.Reply:
  also(fixed(check,xs,ys,k),+zs => width(check,xs,zs,k),keep(False{}))

# Read one column of the current rows. A row that is gone is a fault.
def cell(+ys: Rows(),+i: Nat,c: Nat,next: @+v: Nat -> X.Reply) -> X.Reply:
  Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),next(S.cell(S.row_at(ys,i),c)),X.Failed{})

def node(+xs: Rows(),+j: Nat,c: Nat,next: @+v: Nat -> X.Reply) -> X.Reply:
  Bool.pick(X.Reply,Nat.is_lt(j,S.rows(xs)),next(D.wide(S.row_at(xs,j),c)),X.Failed{})

# The scan ends at the tail field, at the end of the chain or at the first
# field that does not fit. Padding is skipped. The tail is read again for
# each field, from the rows that the previous field left.
def scan(links: Nat,+check: Mode,+i: Nat,+xs: Rows(),+ys: Rows(),+j: Nat) -> X.Reply:
  match links:
    case 0n: X.Failed{}
    case 1n+n:
      +row = S.row_at(xs,j)
      here = Bool.pick(X.Reply,D.active(row),item(check,xs,ys,D.wide(row,10n)),X.Flagged{True{},ys})
      rest = also(here,+zs => scan(n,check,i,xs,zs,D.wide(row,6n)),keep(False{}))
      Bool.pick(X.Reply,D.nonnegative(j),
        cell(ys,i,16n,+stop => Bool.pick(X.Reply,Nat.is_ne(j,stop),
          Bool.pick(X.Reply,Nat.is_lt(j,S.rows(xs)),rest,X.Failed{}),X.Flagged{True{},ys})),X.Flagged{True{},ys})

def prefix(+check: Mode,+xs: Rows(),+ys: Rows(),+i: Nat) -> X.Reply:
  cell(ys,i,3n,+decl => node(xs,decl,4n,+j => scan(1n+S.rows(xs),check,i,xs,ys,j)))

# A record with links relative to itself qualifies, and so does one whose
# tail has them. The tail is asked first and both questions always run.
def linked(+check: Mode,+xs: Rows(),+i: Nat,tail: X.Reply) -> X.Reply:
  also(tail,+zs => also(relative(check,xs,zs,i),keep(True{}),keep(True{})),+zs => relative(check,xs,zs,i))

def element(+check: Mode,+xs: Rows(),+ys: Rows(),+k: Nat) -> X.Reply:
  cell(ys,k,1n,+e => relative(check,xs,ys,e))

# A nested record has already answered for its own tail.
def after(+check: Mode,+xs: Rows(),+ys: Rows(),+i: Nat,tail: @+zs: Rows() -> X.Reply) -> X.Reply:
  also(prefix(check,xs,ys,i),+zs => linked(check,xs,i,tail(zs)),keep(False{}))

# A growing array counts as a tail unless its elements refer to
# themselves. A negative key has no row and is no array.
def growing(+check: Mode,+xs: Rows(),+ys: Rows(),+k: Nat) -> X.Reply:
  Bool.pick(X.Reply,D.nonnegative(k),
    Bool.pick(X.Reply,Nat.is_lt(k,S.rows(ys)),
      Bool.pick(X.Reply,K.growing(S.row_at(ys,k)),flip(self(check,xs,ys,k)),X.Flagged{False{},ys}),X.Failed{}),
    X.Flagged{False{},ys})

def Child() -> Type:
  @+ys: Rows() -> @+k: Nat -> X.Reply

def follow(+check: Mode,+xs: Rows(),+ys: Rows(),+i: Nat,+k: Nat,child: Child()) -> X.Reply:
  also(growing(check,xs,ys,k),+zs => after(check,xs,zs,i,+ts => element(check,xs,ts,k)),
    +zs => also(child(zs,k),+ts => after(check,xs,ts,i,keep(True{})),keep(False{})))

def record(+check: Mode,+xs: Rows(),+ys: Rows(),+i: Nat,child: Child()) -> X.Reply:
  cell(ys,i,16n,+stop => node(xs,stop,10n,+k => follow(check,xs,ys,i,k,child)))

# Only a record with a declaration, no root of its own and a tail field.
def candidate(+xs: Rows(),+row: List<&2,Nat>) -> Bool:
  Bool.and(Bool.not(D.root(S.row_at(xs,S.cell(row,3n)))),D.nonnegative(S.cell(row,16n)))

def inspect(+check: Mode,+xs: Rows(),+ys: Rows(),+i: Nat,child: Child()) -> X.Reply:
  also(size(check,xs,ys,i),+zs => record(check,xs,zs,i,child),keep(False{}))

def choose(+check: Mode,+xs: Rows(),+ys: Rows(),+i: Nat,child: Child()) -> X.Reply:
  +row = S.row_at(ys,i)
  +decl = S.cell(row,3n)
  +no : X.Reply = X.Flagged{False{},ys}
  Bool.pick(X.Reply,Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(decl)),
    Bool.pick(X.Reply,Nat.is_lt(decl,S.rows(xs)),
      Bool.pick(X.Reply,candidate(xs,row),inspect(check,xs,ys,i,child),no),X.Failed{}),no)

# The condition of the cache calls is stricter than the cast of the key.
def fits(+check: Mode,+i: Nat) -> Bool:
  Bool.pick(Bool,strict(check),L.small(i),D.valid_key(policy(check),i))

def query(+check: Mode,+xs: Rows(),+ys: Rows(),+i: Nat,child: Child()) -> X.Reply:
  Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},
    Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),fits(check,i)),
      X.select(ys,lookup(ys,i),commit(i,choose(check,xs,ys,i,child))),X.Failed{}))

def run(depth: Nat,+check: Mode,+xs: Rows(),+ys: Rows(),+i: Nat) -> X.Reply:
  match depth:
    case 0n: X.Failed{}
    case 1n+n: query(check,xs,ys,i,+zs => +k => run(n,check,xs,zs,k))

def result(+check: Mode,+xs: Rows(),+ys: Rows(),i: Nat) -> S.Value:
  X.value(xs,run(1n+S.rows(ys),check,xs,ys,i))
