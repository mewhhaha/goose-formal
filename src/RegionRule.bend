import Base
import ./ImageTypeRule.bend as X
import ./RegionCache.bend as C
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D

# Mode 0 is a struct, 1 a tuple, 2 an enum. Only struct fields can
# be skipped for padding. Each edge carries the last child's receiver.
def active(mode: Nat,row: List<&2,Nat>) -> Bool:
  Bool.or(Nat.is_ne(mode,0n),D.active(row))

def maximum(+acc: Nat,+w: Nat) -> Nat:
  Bool.pick(Nat,Cmp.is_gt(Z.compare(w,acc)),w,acc)

def add(v: S.Value,ys: List<&2,List<&2,Nat>>) -> C.Reply:
  match v:
    case S.Good{S.Word{w}}: C.Width{w,ys}
    case _: C.Failed{}

def combine(p: S.Policy,mode: Nat,+acc: Nat,r: C.Reply) -> C.Reply:
  match r:
    case C.Failed{}: C.Failed{}
    case C.Width{+w,+ys}:
      Bool.pick(C.Reply,Nat.is_eq(mode,2n),C.Width{maximum(acc,w),ys},
        add(S.calculate(S.Plus{},False{},p,S.word(acc),S.word(w)),ys))

def onward(r: C.Reply,row: List<&2,Nat>,
           rest: @+store: List<&2,List<&2,Nat>> -> @+cursor: D.Cursor -> @+seed: Nat -> C.Reply) -> C.Reply:
  match r:
    case C.Failed{}: C.Failed{}
    case C.Width{w,zs}: rest(zs,D.At{D.wide(row,6n)},w)

def visit(p: S.Policy,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: D.Cursor,+acc: Nat,
          child: @+key: Nat -> C.Reply,
          rest: @+store: List<&2,List<&2,Nat>> -> @+cursor: D.Cursor -> @+seed: Nat -> C.Reply) -> C.Reply:
  match at:
    case D.NoFields{}: C.Width{acc,ys}
    case D.Outside{}: C.Failed{}
    case D.At{+j}:
      +row = S.row_at(xs,j)
      next = Bool.pick(C.Reply,active(mode,row),combine(p,mode,acc,child(D.wide(row,10n))),C.Width{acc,ys})
      Bool.pick(C.Reply,D.nonnegative(j),
        Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),onward(next,row,rest),C.Failed{}),C.Width{acc,ys})

def array(+k: Nat) -> Nat:
  Bool.pick(Nat,Bool.or(Bool.or(Nat.is_eq(k,0n),Nat.is_eq(k,1n)),Nat.is_eq(k,2n)),0n,1n)

def mode(+k: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_eq(k,8n),0n,Bool.pick(Nat,Nat.is_eq(k,9n),2n,1n))

def first(xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> D.Cursor:
  +k = S.cell(row,0n)
  Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{S.cell(row,4n)},D.first(xs,k,S.cell(row,3n)))

def container(+k: Nat,+d: Nat) -> Bool:
  Bool.or(Bool.and(Nat.is_eq(k,8n),D.nonnegative(d)),
    Bool.or(Nat.is_eq(k,13n),Bool.and(Nat.is_eq(k,9n),D.nonnegative(d))))

def choose(xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           fields: @+mode: Nat -> @+store: List<&2,List<&2,Nat>> -> @+start: D.Cursor -> C.Reply) -> C.Reply:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  Bool.pick(C.Reply,Nat.is_lt(i,S.rows(ys)),
    Bool.pick(C.Reply,Nat.is_eq(k,5n),C.Width{array(S.cell(row,9n)),ys},
      Bool.pick(C.Reply,container(k,S.cell(row,3n)),fields(mode(k),ys,first(xs,row)),C.Width{0n,ys})),C.Failed{})

# The image predicate can change many rows. Inspect the type and
# perform every subsequent action on its returned table.
def after(xs: List<&2,List<&2,Nat>>,i: Nat,r: X.Reply,
          fields: @+mode: Nat -> @+store: List<&2,List<&2,Nat>> -> @+start: D.Cursor -> C.Reply) -> C.Reply:
  match r:
    case X.Failed{}: C.Failed{}
    case X.Flagged{True{},ys}: C.Width{1n,ys}
    case X.Flagged{False{},ys}: choose(xs,ys,i,fields)

def query(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          fields: @+mode: Nat -> @+store: List<&2,List<&2,Nat>> -> @+start: D.Cursor -> C.Reply) -> C.Reply:
  C.query(p,ys,i,after(xs,i,X.run(p,xs,ys,i),fields))

def run(plan: S.Schedule,+p: S.Policy,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        at: D.Cursor,acc: Nat) -> C.Reply:
  match plan:
    case S.Query{fields}:
      match at:
        case D.At{i}: query(p,xs,ys,i,+kind => +zs => +j => run(fields,p,kind,xs,zs,j,0n))
        case _: C.Failed{}
    case S.Visit{sub,tail}:
      visit(p,mode,xs,ys,at,acc,+key => run(sub,p,1n,xs,ys,D.At{key},0n),
        +zs => +j => +a => run(tail,p,mode,xs,zs,j,a))
    case _: C.Failed{}

def result(p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  C.value(xs,run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),p,1n,xs,ys,D.At{i},0n))
