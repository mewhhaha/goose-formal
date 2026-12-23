import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B

# Whether a node is an integer literal, possibly under unary minus or
# bitwise not, a binary operation on such nodes, or the name of an
# immutable global whose declaration has no type and such a value. The
# answer is no once a path has more nodes than the limit.
def link(row: List<&2,Nat>,field: Nat) -> Nat:
  S.link(True{},S.cell(row,field))

def negative(+i: Nat) -> Bool:
  Cmp.is_lt(Z.compare(i,0n))

def fixed(+xs: List<&2,List<&2,Nat>>,+s: List<&2,Nat>) -> Bool:
  Bool.and(Bool.and(Bool.and(Nat.is_ne(B.masked(64n,S.cell(s,5n),2n),0n),Nat.is_eq(B.masked(64n,S.cell(s,5n),8n),0n)),
    Bool.not(negative(S.cell(s,2n)))),negative(link(S.row_at(xs,S.cell(s,2n)),7n)))

# The answer at a row, given the answers at the rows it links to.
def answer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: List<&2,Nat>,+left: Bool,right: Bool,value: Bool) -> Bool:
  +kind = link(r,2n)
  +op = S.cell(r,0n)
  Bool.pick(Bool,Nat.is_eq(kind,12n),True{},
  Bool.pick(Bool,Bool.and(Nat.is_eq(kind,18n),Bool.or(Nat.is_eq(op,22n),Nat.is_eq(op,48n))),left,
  Bool.pick(Bool,Nat.is_eq(kind,19n),Bool.and(left,right),
  Bool.pick(Bool,Bool.and(Nat.is_eq(kind,17n),Bool.not(negative(link(r,11n)))),
    Bool.and(fixed(xs,S.row_at(ys,link(r,11n))),value),False{}))))

def literal(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+ +k:
      +r = S.row_at(xs,i)
      +s = S.row_at(ys,link(r,11n))
      Bool.pick(Bool,negative(i),False{},answer(xs,ys,r,literal(k,xs,ys,link(r,7n)),
        literal(k,xs,ys,link(r,8n)),literal(k,xs,ys,link(S.row_at(xs,S.cell(s,2n)),8n))))

# The links that the check follows. An operator has a left operand, and
# a binary one a right operand. A name leads to its declaration's value.
def declaration() -> List<&2,S.Step>:
  [S.Step{4n,2n,False{}},S.Step{4n,8n,True{}}]

def names() -> List<&2,S.Step>:
  S.Step{11n,11n,True{}} <> declaration()

def naming() -> List<&2,S.Route>:
  [S.Route{S.TagIs{2n,True{},17n},names(),True{}}]

def binary() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},19n},[S.Step{4n,8n,True{}}],True{}} <> naming()

def routes() -> List<&2,S.Route>:
  S.Route{S.Either{S.TagIs{2n,True{},18n},S.TagIs{2n,True{},19n}},[S.Step{4n,7n,True{}}],True{}} <> binary()

# The entry condition for any routes. A caller checks it before each call,
# and also before each call that the query makes to itself.
def requires(+es: List<&2,S.Route>,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},d,S.word(0n)),S.reaches(r,4n,es,64n,i,d))

def guard(on: Bool,condition: S.Value,v: S.Value) -> S.Value:
  match on:
    case False{}: v
    case True{}: S.choose(condition,v,S.Fault{})

# The same query over the source values of one call. The row, its symbol
# and the declaration are parameters, as are the answers of the calls.
def next(d: S.Value,p: S.Policy) -> S.Value:
  S.calculate(S.Plus{},False{},p,d,S.word(1n))

def row(r: S.Value,table: Nat,i: S.Value) -> S.Value:
  S.apply(~S.index,S.member(r,table),i)

def child(n: S.Value,field: Nat) -> S.Value:
  S.widen32(S.member(n,field))

def column(r: S.Value,s: S.Value,field: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,S.member(s,2n),S.word(field)))

def equals(p: S.Policy,x: S.Value,n: Nat) -> S.Value:
  S.binary(S.Eq{},p,x,S.word(n))

def both(p: S.Policy,x: S.Value,y: S.Value) -> S.Value:
  S.binary(S.And{},p,x,y)

def either(p: S.Policy,x: S.Value,y: S.Value) -> S.Value:
  S.binary(S.Or{},p,x,y)

def flag(p: S.Policy,s: S.Value,mask: Nat) -> S.Value:
  S.binary(S.BitAnd{64n},p,S.member(s,5n),S.word(mask))

def constant(+p: S.Policy,+s: S.Value,type_link: S.Value) -> S.Value:
  both(p,both(p,both(p,S.binary(S.Ne{},p,flag(p,s,2n),S.word(0n)),equals(p,flag(p,s,8n),0n)),
    S.binary(S.SignedGe{},p,S.member(s,2n),S.word(0n))),
    S.binary(S.SignedLt32{},p,type_link,S.word(0n)))

def kinds(+p: S.Policy,+n: S.Value,+s: S.Value,type_link: S.Value,
          +left: S.Value,right: S.Value,value: S.Value) -> S.Value:
  +kind = child(n,2n)
  +op = S.member(n,0n)
  S.choose(equals(p,kind,12n),S.bit(True{}),
  S.choose(both(p,equals(p,kind,18n),either(p,equals(p,op,22n),equals(p,op,48n))),left,
  S.choose(equals(p,kind,19n),both(p,left,right),
  S.choose(both(p,equals(p,kind,17n),S.binary(S.SignedGe32{},p,S.member(n,11n),S.word(0n))),
    S.seq(s,S.choose(constant(p,s,type_link),value,S.bit(False{}))),S.bit(False{})))))

def stops(+p: S.Policy,+i: S.Value,+d: S.Value,+n: S.Value,body: S.Value) -> S.Value:
  S.choose(either(p,S.binary(S.SignedLt{},p,i,S.word(0n)),S.binary(S.SignedGt{},p,d,S.word(64n))),
    S.bit(False{}),S.seq(n,body))

def step(+p: S.Policy,+i: S.Value,+d: S.Value,+n: S.Value,body: S.Value) -> S.Value:
  S.seq(i,S.seq(d,stops(p,i,d,n,body)))

# One call with the answers of its recursive calls left open.
def turned(on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,left: S.Value,right: S.Value,value: S.Value) -> S.Value:
  +v = row(r,4n,i)
  +s = row(r,11n,child(v,11n))
  S.seq(r,S.seq(i,S.seq(d,guard(on,requires(routes(),r,i,d),stops(p,i,d,v,kinds(p,v,s,column(r,s,7n),left,right,value))))))

def turn(+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,left: S.Value,right: S.Value,value: S.Value) -> S.Value:
  turned(False{},p,r,i,d,left,right,value)

# The query with or without a check of its entry condition in every call.
def trial(+on: Bool,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  match n:
    case 0n: S.seq(r,S.seq(i,S.seq(d,guard(on,requires(routes(),r,i,d),S.Fault{}))))
    case 1n+ +k:
      +e = next(d,p)
      +v = row(r,4n,i)
      +s = row(r,11n,child(v,11n))
      turned(on,p,r,i,d,trial(on,k,p,r,child(v,7n),e),trial(on,k,p,r,child(v,8n),e),trial(on,k,p,r,S.widen32(column(r,s,8n)),e))

def walk(n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  trial(False{},n,p,r,i,d)

# The part of a call that depends on its row and the next depth.
def part(+on: Bool,+k: Nat,+p: S.Policy,+r: S.Value,+e: S.Value,+v: S.Value) -> S.Value:
  +s = row(r,11n,child(v,11n))
  S.seq(v,kinds(p,v,s,column(r,s,7n),trial(on,k,p,r,child(v,7n),e),
    trial(on,k,p,r,child(v,8n),e),trial(on,k,p,r,S.widen32(column(r,s,8n)),e)))

def rest(+k: Nat,+p: S.Policy,+r: S.Value,+e: S.Value,+v: S.Value) -> S.Value:
  part(False{},k,p,r,e,v)
