import Base
import ./Bits.bend as B
import ./MemoRows.bend as M
import ./MemoInsert.bend as I
import ./Semantics.bend as S
import ./Signed.bend as Z

# The only successful answers are 0, 1 and 2. A stale matching
# tag behaves exactly like a real hit, even on an invalid type graph.
type Class is Data:
  Class0{}
  Class1{}
  Class2{}

type Reply is Data:
  Failed{}
  Sized{level: Class, rows: List<&2,List<&2,Nat>>}

type Cursor is Data:
  NoFields{}
  At{index: Nat}
  Outside{}

type Decision is Data:
  Direct{level: Class}
  Fields{first: Cursor, initial: Class}

def size(c: Class) -> Nat:
  match c:
    case Class0{}: 0n
    case Class1{}: 1n
    case Class2{}: 2n

def maximum(a: Class,b: Class) -> Class:
  match a b:
    case Class0{} c: c
    case Class1{} Class2{}: Class2{}
    case Class1{} _: Class1{}
    case Class2{} _: Class2{}

def record(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{4n,S.Table{xs},M.owner(ys)}

def value(xs: List<&2,List<&2,Nat>>,r: Reply) -> S.Value:
  match r:
    case Failed{}: S.Fault{}
    case Sized{c,ys}: S.Good{S.Pair{S.Word{size(c)},record(xs,ys)}}

def index(at: Cursor) -> S.Value:
  match at:
    case NoFields{}: S.boundary(True{},0n)
    case At{i}: S.word(i)
    case Outside{}: S.Fault{}

def nonnegative(x: Nat) -> Bool:
  Cmp.is_ge(Z.compare(x,0n))

def valid_key(p: S.Policy,i: Nat) -> Bool:
  match p:
    case S.Exact{}: S.fits32(S.word(i))
    case S.Modulo{m}: True{}

def cached(miss: Bool, low: Bool, high: Bool) -> Maybe<&2,Class>:
  match miss low high:
    case True{} _ _: None{}
    case False{} False{} False{}: None{}
    case False{} True{} False{}: Some{Class0{}}
    case False{} False{} True{}: Some{Class1{}}
    case False{} True{} True{}: Some{Class2{}}

def lookup(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> Maybe<&2,Class>:
  +old = M.bits(ys,i)
  cached(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))

def wide(row: List<&2,Nat>,k: Nat) -> Nat:
  S.link(True{},S.cell(row,k))

def first(+xs: List<&2,List<&2,Nat>>, +kind: Nat, +decl: Nat) -> Cursor:
  +container = Bool.or(Nat.is_eq(kind,8n),Nat.is_eq(kind,9n))
  Bool.pick(Cursor,Bool.and(container,nonnegative(decl)),
    Bool.pick(Cursor,Nat.is_lt(decl,S.rows(xs)),At{wide(S.row_at(xs,decl),4n)},Outside{}),NoFields{})

def array(+kind: Nat,count: Nat) -> Class:
  +limited = Nat.is_eq(kind,2n)
  Bool.pick(Class,Bool.or(Nat.is_eq(kind,0n),Bool.and(limited,nonnegative(count))),
    Class0{},Bool.pick(Class,Bool.or(Nat.is_eq(kind,1n),limited),Class1{},Class2{}))

def choose(xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> Decision:
  +k = S.cell(row,0n)
  +enum = Nat.is_eq(k,9n)
  Bool.pick(Decision,Nat.is_eq(k,3n),
    Direct{Bool.pick(Class,Nat.is_ne(S.cell(row,10n),0n),Class1{},Class0{})},
  Bool.pick(Decision,Nat.is_eq(k,7n),
    Direct{Bool.pick(Class,Nat.is_eq(S.cell(row,11n),0n),Class1{},Class0{})},
  Bool.pick(Decision,Nat.is_eq(k,5n),Direct{array(S.cell(row,9n),S.cell(row,2n))},
  Bool.pick(Decision,Bool.and(enum,Nat.is_eq(B.single(31n,S.cell(row,5n)),0n)),Direct{Class0{}},
    Fields{first(xs,k,S.cell(row,3n)),Bool.pick(Class,enum,Class1{},Class0{})}))))

def root(+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(wide(row,2n),5n),Nat.is_ne(B.single(43n,S.cell(row,1n)),0n))

# The root override observes the receiver returned by the last child.
def override(+xs: List<&2,List<&2,Nat>>, +i: Nat,r: Reply) -> Reply:
  match r:
    case Failed{}: Failed{}
    case Sized{+c,+ys}:
      +row = S.row_at(ys,i)
      +d = S.cell(row,3n)
      +active = Bool.and(Nat.is_eq(S.cell(row,0n),8n),nonnegative(d))
      Bool.pick(Reply,Nat.is_eq(size(c),0n),Sized{c,ys},
        Bool.pick(Reply,Nat.is_lt(i,S.rows(ys)),
          Bool.pick(Reply,active,
            Bool.pick(Reply,Nat.is_lt(d,S.rows(xs)),
              Sized{Bool.pick(Class,root(S.row_at(xs,d)),Class2{},c),ys},Failed{}),
            Sized{c,ys}),Failed{}))

def changed(ys: List<&2,List<&2,Nat>>, +id: Nat,c: Class) -> List<&2,List<&2,Nat>>:
  I.replace(M.clean(ys,id,B.low(32n,id)),id,0n,1n+size(c))

def write(+i: Nat, r: Reply) -> Reply:
  match r:
    case Failed{}: Failed{}
    case Sized{+c,+ys}:
      Bool.pick(Reply,Nat.is_lt(i,S.rows(ys)),Sized{c,changed(ys,i,c)},Failed{})

def decide(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,kind: Decision,
           loop: @+cursor: Cursor -> @+seed: Class -> Reply) -> Reply:
  match kind:
    case Direct{c}: Sized{c,ys}
    case Fields{first,seed}: override(xs,i,loop(first,seed))

def select(hit: Maybe<&2,Class>,ys: List<&2,List<&2,Nat>>,i: Nat,result: Reply) -> Reply:
  match hit:
    case None{}: write(i,result)
    case Some{c}: Sized{c,ys}

def query(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          loop: @+cursor: Cursor -> @+seed: Class -> Reply) -> Reply:
  kind = choose(xs,S.row_at(ys,i))
  selected = select(lookup(ys,i),ys,i,decide(xs,ys,i,kind,loop))
  Bool.pick(Reply,Cmp.is_lt(Z.compare(i,0n)),Sized{Class0{},ys},
    Bool.pick(Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),valid_key(p,i)),selected,Failed{}))

def join(acc: Class,r: Reply) -> Reply:
  match r:
    case Failed{}: Failed{}
    case Sized{c,ys}: Sized{maximum(acc,c),ys}

def active(row: List<&2,Nat>) -> Bool:
  Nat.is_eq(B.single(19n,S.cell(row,1n)),0n)

def onward(change: Reply,row: List<&2,Nat>,
           rest: @+store: List<&2,List<&2,Nat>> -> @+cursor: Cursor -> @+seed: Class -> Reply) -> Reply:
  match change:
    case Failed{}: Failed{}
    case Sized{level,after}: rest(after,At{wide(row,6n)},level)

def visit(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,+start: Cursor,+acc: Class,
          child: @+key: Nat -> Reply,
          rest: @+store: List<&2,List<&2,Nat>> -> @+cursor: Cursor -> @+seed: Class -> Reply) -> Reply:
  match start:
    case Outside{}: Failed{}
    case NoFields{}: Sized{acc,ys}
    case At{+i}:
      +row = S.row_at(xs,i)
      change = Bool.pick(Reply,active(row),join(acc,child(wide(row,10n))),Sized{acc,ys})
      next = onward(change,row,rest)
      Bool.pick(Reply,nonnegative(i),
        Bool.pick(Reply,Nat.is_lt(i,S.rows(xs)),next,Failed{}),Sized{acc,ys})

# Instrumented copies guard every backedge with the callee's full
# entry condition. Keep the smaller traversal budget for its body.
def permitted(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  S.layout(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n},xs,ys,S.word(i))

def check(guard: Bool,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,+next: Reply) -> Reply:
  match guard:
    case True{}: Bool.pick(Reply,permitted(xs,ys,i),next,Failed{})
    case False{}: next

def traverse(+guard: Bool,schedule: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        at: Cursor,acc: Class) -> Reply:
  match schedule:
    case S.NoChild{}: Failed{}
    case S.Exhausted{}: Failed{}
    case S.Query{fields}:
      match at:
        case At{i}: query(p,xs,ys,i,+j => +a => traverse(guard,fields,p,xs,ys,j,a))
        case _: Failed{}
    case S.Visit{sub,again}:
      visit(xs,ys,at,acc,+k => check(guard,xs,ys,k,traverse(guard,sub,p,xs,ys,At{k},Class0{})),
        +out => +j => +a => traverse(guard,again,p,xs,out,j,a))

def route(+guard: Bool,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
          +i: Nat,kind: Decision) -> Reply:
  decide(xs,ys,i,kind,+j => +a => traverse(guard,s,p,xs,ys,j,a))

def run(schedule: S.Schedule,p: S.Policy,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,
        at: Cursor,acc: Class) -> Reply:
  traverse(False{},schedule,p,xs,ys,at,acc)

def path(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +i: Nat,kind: Decision) -> Reply:
  decide(xs,ys,i,kind,+j => +a => run(s,p,xs,ys,j,a))

def result(p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  plan = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  value(xs,run(plan,p,xs,ys,At{i},Class0{}))
