import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./NumericRange.bend as NR
import ./NumericResult.bend as NU
import ./LiteralTree.bend as L

# Whether a node is a number, possibly under unary minus, a binary
# operation on such nodes, or the name of an immutable variable whose
# declaration has no type and such a value. A name that is not global
# also needs a floating type. The answer is no once a path has more
# nodes than the limit.
def floating(+ts: List<&2,List<&2,Nat>>,+id: Nat) -> Bool:
  Bool.or(Nat.is_eq(NU.result(ts,id),10n),Nat.is_eq(NU.result(ts,id),11n))

def variable(+xs: List<&2,List<&2,Nat>>,+s: List<&2,Nat>) -> Bool:
  +j = S.cell(s,2n)
  Bool.and(Bool.and(Bool.and(Bool.not(L.negative(j)),Nat.is_eq(B.masked(64n,S.cell(s,5n),8n),0n)),
    Nat.is_eq(L.link(S.row_at(xs,j),2n),10n)),L.negative(L.link(S.row_at(xs,j),7n)))

def constant(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+r: List<&2,Nat>,+s: List<&2,Nat>) -> Bool:
  Bool.and(variable(xs,s),Bool.or(Nat.is_ne(B.masked(64n,S.cell(s,5n),2n),0n),floating(ts,L.link(r,10n))))

def operation(+r: List<&2,Nat>,+left: Bool,right: Bool) -> Bool:
  +kind = L.link(r,2n)
  Bool.pick(Bool,Bool.and(Nat.is_eq(kind,18n),Nat.is_eq(S.cell(r,0n),22n)),left,
    Bool.pick(Bool,Nat.is_eq(kind,19n),Bool.and(left,right),False{}))

# The answer at a row, given the answers at the rows it links to.
def answer(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: List<&2,Nat>,
           +left: Bool,+right: Bool,value: Bool) -> Bool:
  +kind = L.link(r,2n)
  +l = L.link(r,11n)
  Bool.pick(Bool,Bool.or(Nat.is_eq(kind,13n),Nat.is_eq(kind,12n)),True{},
  Bool.pick(Bool,Bool.and(Bool.and(Nat.is_eq(kind,17n),Bool.not(L.negative(l))),constant(xs,ts,r,S.row_at(ys,l))),value,
    operation(r,left,right)))

def number(n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+ +k:
      +r = S.row_at(xs,i)
      +s = S.row_at(ys,L.link(r,11n))
      Bool.pick(Bool,L.negative(i),False{},answer(xs,ts,ys,r,number(k,xs,ts,ys,L.link(r,7n)),
        number(k,xs,ts,ys,L.link(r,8n)),number(k,xs,ts,ys,L.link(S.row_at(xs,S.cell(s,2n)),8n))))

# The links of a literal tree, and the type that a name asks for.
def typing() -> List<&2,S.Route>:
  [S.Route{S.TagIs{2n,True{},17n},[S.Step{5n,10n,True{}}],False{}}]

def naming() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},17n},L.names(),True{}} <> typing()

def binary() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},19n},[S.Step{4n,8n,True{}}],True{}} <> naming()

def routes() -> List<&2,S.Route>:
  S.Route{S.Either{S.TagIs{2n,True{},18n},S.TagIs{2n,True{},19n}},[S.Step{4n,7n,True{}}],True{}} <> binary()

# The entry conditions that a caller checks: that of the type query, and
# that of the tree query with the calls it makes to itself.
type Checks is Data:
  Check{types: Bool, calls: Bool}

def on_types(c: Checks) -> Bool:
  match c:
    case Check{t,q}: t

def on_calls(c: Checks) -> Bool:
  match c:
    case Check{t,q}: q

def none() -> Checks:
  Check{False{},False{}}

def known(+p: S.Policy,+r: S.Value,+id: S.Value) -> S.Value:
  S.binary(S.Or{},p,S.binary(S.SignedLe{},p,id,S.word(11n)),
    S.binary(S.Lt{},p,id,S.length(S.member(r,5n))))

# The same query over the source values of one call. The numeric type
# query comes first. Its record and type are any source values.
def first(v: S.Value,+p: S.Policy) -> S.Value:
  S.choose(S.binary(S.Ne{},p,L.flag(p,v,1n),S.word(0n)),S.word(6n),S.word(2n))

def tests(+p: S.Policy,+id: S.Value,+v: S.Value,tail: S.Value) -> S.Value:
  +f = first(v,p)
  S.choose(S.binary(S.SignedLt{},p,id,S.word(0n)),id,
  S.choose(S.binary(S.SignedLe{},p,id,S.word(11n)),id,
  S.seq(v,S.choose(L.equals(p,S.member(v,0n),4n),
    S.choose(L.equals(p,S.member(v,2n),32n),S.word(10n),S.word(11n)),
  S.choose(S.binary(S.Ne{},p,S.member(v,0n),S.word(3n)),id,
  S.choose(L.equals(p,S.member(v,10n),1n),S.word(5n),S.seq(f,S.seq(f,tail))))))))

def body(+p: S.Policy,+id: S.Value,+v: S.Value,tail: S.Value) -> S.Value:
  S.seq(id,tests(p,id,v,tail))

def search(+p: S.Policy,+r: S.Value,+id: S.Value) -> S.Value:
  +v = L.row(r,5n,id)
  +f = first(v,p)
  +t = S.member(r,5n)
  NR.run(S.visits(t),t,id,S.member(v,2n),f,f,p)

def asked(on: Bool,+p: S.Policy,+r: S.Value,+id: S.Value) -> S.Value:
  S.seq(r,S.seq(id,L.guard(on,known(p,r,id),tests(p,id,L.row(r,5n,id),search(p,r,id)))))

def numeric(+p: S.Policy,+r: S.Value,+id: S.Value) -> S.Value:
  asked(False{},p,r,id)

def float(+p: S.Policy,+t: S.Value) -> S.Value:
  S.seq(t,L.either(p,L.equals(p,t,10n),L.equals(p,t,11n)))

def kept(+p: S.Policy,+s: S.Value,+kind: S.Value,+type_link: S.Value,+t: S.Value) -> S.Value:
  L.both(p,L.both(p,L.both(p,L.both(p,S.binary(S.SignedGe{},p,S.member(s,2n),S.word(0n)),L.equals(p,L.flag(p,s,8n),0n)),
    L.equals(p,S.widen32(kind),10n)),S.binary(S.SignedLt32{},p,type_link,S.word(0n))),
    L.either(p,S.binary(S.Ne{},p,L.flag(p,s,2n),S.word(0n)),float(p,t)))

def operands(+p: S.Policy,+n: S.Value,+left: S.Value,right: S.Value) -> S.Value:
  +kind = L.child(n,2n)
  S.choose(L.both(p,L.equals(p,kind,18n),L.equals(p,S.member(n,0n),22n)),left,
    S.choose(L.equals(p,kind,19n),L.both(p,left,right),S.bit(False{})))

# The name of anything else continues with the remaining tests, so that
# both copies of those tests appear, each with its own calls.
def named(+p: S.Policy,+r: S.Value,+s: S.Value,+t: S.Value,value: S.Value,other: S.Value) -> S.Value:
  S.seq(s,S.seq(S.member(s,2n),S.choose(kept(p,s,L.column(r,s,2n),L.column(r,s,7n),t),value,other)))

def kinds(+p: S.Policy,+n: S.Value,name: S.Value,other: S.Value) -> S.Value:
  +kind = L.child(n,2n)
  S.choose(L.either(p,L.equals(p,kind,13n),L.equals(p,kind,12n)),S.bit(True{}),
    S.choose(L.both(p,L.equals(p,kind,17n),S.binary(S.SignedGe32{},p,S.member(n,11n),S.word(0n))),name,other))

# One call with the answers of its recursive calls left open.
def turned(on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+t: S.Value,value: S.Value,
           +a: S.Value,b: S.Value,+x: S.Value,y: S.Value) -> S.Value:
  +n = L.row(r,4n,i)
  +s = L.row(r,11n,L.child(n,11n))
  S.seq(r,S.seq(i,S.seq(d,L.guard(on,L.requires(routes(),r,i,d),
    L.stops(p,i,d,n,kinds(p,n,named(p,r,s,t,value,operands(p,n,a,b)),operands(p,n,x,y)))))))

def turn(+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+t: S.Value,value: S.Value,
         +a: S.Value,b: S.Value,+x: S.Value,y: S.Value) -> S.Value:
  turned(False{},p,r,i,d,t,value,a,b,x,y)

# The query with or without checks of the entry conditions.
def trial(+on: Checks,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  match n:
    case 0n: S.seq(r,S.seq(i,S.seq(d,L.guard(on_calls(on),L.requires(routes(),r,i,d),S.Fault{}))))
    case 1n+ +k:
      +e = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      turned(on_calls(on),p,r,i,d,asked(on_types(on),p,r,L.child(v,10n)),trial(on,k,p,r,S.widen32(L.column(r,s,8n)),e),
        trial(on,k,p,r,L.child(v,7n),e),trial(on,k,p,r,L.child(v,8n),e),
        trial(on,k,p,r,L.child(v,7n),e),trial(on,k,p,r,L.child(v,8n),e))

def walk(n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  trial(none(),n,p,r,i,d)

# The part of a call that depends on its row and the next depth.
def part(+on: Checks,+k: Nat,+p: S.Policy,+r: S.Value,+e: S.Value,+v: S.Value) -> S.Value:
  +s = L.row(r,11n,L.child(v,11n))
  +other = operands(p,v,trial(on,k,p,r,L.child(v,7n),e),trial(on,k,p,r,L.child(v,8n),e))
  S.seq(v,kinds(p,v,named(p,r,s,asked(on_types(on),p,r,L.child(v,10n)),trial(on,k,p,r,S.widen32(L.column(r,s,8n)),e),other),other))

def rest(+k: Nat,+p: S.Policy,+r: S.Value,+e: S.Value,+v: S.Value) -> S.Value:
  part(none(),k,p,r,e,v)
