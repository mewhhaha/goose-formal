import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./NumericResult.bend as NU
import ./LiteralTree.bend as L
import ./FloatTree.bend as F
import ./LiteralScalar.bend as Sc

# Whether a node stands for a floating literal: a number, the name of an
# immutable variable with a floating type, no written type and such a
# value, or an expression built from such nodes. A block that yields a
# value counts with its last node and a conditional with both arms. The operands of floating arithmetic may
# also have an integer type. Arithmetic of another type needs integer
# literals only. The answer is no once a path has more nodes than the limit.
def typed(+ts: List<&2,List<&2,Nat>>,+r: List<&2,Nat>) -> Nat:
  NU.result(ts,L.link(r,10n))

def arithmetic(+op: Nat) -> Bool:
  Bool.or(Bool.or(Bool.or(Bool.or(Nat.is_eq(op,21n),Nat.is_eq(op,22n)),Nat.is_eq(op,23n)),Nat.is_eq(op,24n)),Nat.is_eq(op,25n))

def tail(+r: List<&2,Nat>) -> Bool:
  Nat.is_ne(B.masked(64n,S.cell(r,1n),64n),0n)

def operands(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+r: List<&2,Nat>,left: Bool,right: Bool,whole: Bool) -> Bool:
  Bool.pick(Bool,Bool.not(Sc.floating(typed(ts,r))),whole,
    Bool.and(Bool.or(Sc.integral(typed(ts,S.row_at(xs,L.link(r,7n)))),left),
      Bool.or(Sc.integral(typed(ts,S.row_at(xs,L.link(r,8n)))),right)))

# The answer at a row, given the answers at the rows it links to and that
# of the integer check at the row itself.
def other(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+r: List<&2,Nat>,+left: Bool,+right: Bool,third: Bool,last: Bool,whole: Bool) -> Bool:
  +kind = L.link(r,2n)
  +op = S.cell(r,0n)
  Bool.pick(Bool,Bool.and(Nat.is_eq(kind,11n),tail(r)),last,
  Bool.pick(Bool,Bool.and(Nat.is_eq(kind,27n),Bool.not(L.negative(L.link(r,9n)))),Bool.and(right,third),
  Bool.pick(Bool,Bool.and(Nat.is_eq(kind,18n),Nat.is_eq(op,22n)),left,
  Bool.pick(Bool,Bool.and(Nat.is_eq(kind,19n),arithmetic(op)),operands(xs,ts,r,left,right,whole),False{}))))

def answer(+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: List<&2,Nat>,
           +left: Bool,+right: Bool,+third: Bool,+last: Bool,+value: Bool,+whole: Bool) -> Bool:
  +kind = L.link(r,2n)
  +l = L.link(r,11n)
  Bool.pick(Bool,Bool.or(Nat.is_eq(kind,13n),Nat.is_eq(kind,12n)),True{},
  Bool.pick(Bool,Bool.and(Bool.and(Bool.and(Nat.is_eq(kind,17n),Bool.not(L.negative(l))),Sc.floating(typed(ts,r))),F.variable(xs,S.row_at(ys,l))),
    value,other(xs,ts,r,left,right,third,last,whole)))

def number(n: Nat,+xs: List<&2,List<&2,Nat>>,+ts: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+ +k:
      +r = S.row_at(xs,i)
      +s = S.row_at(ys,L.link(r,11n))
      Bool.pick(Bool,L.negative(i),False{},answer(xs,ts,ys,r,number(k,xs,ts,ys,L.link(r,7n)),number(k,xs,ts,ys,L.link(r,8n)),
        number(k,xs,ts,ys,L.link(r,9n)),number(k,xs,ts,ys,L.link(r,5n)),
        number(k,xs,ts,ys,L.link(S.row_at(xs,S.cell(s,2n)),8n)),L.literal(k,xs,ys,i)))

# The rows that the check visits, and the types that it asks for. It reads
# the types of both operands of arithmetic without a test for their links.
def last_route() -> List<&2,S.Route>:
  [S.Route{S.TagIs{2n,True{},19n},[S.Need{4n,8n,True{}},S.Step{5n,10n,True{}}],False{}}]

def left_type() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},19n},[S.Need{4n,7n,True{}},S.Step{5n,10n,True{}}],False{}} <> last_route()

def otherwise() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},27n},[S.Step{4n,9n,True{}}],True{}} <> left_type()

def then() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},27n},[S.Step{4n,8n,True{}}],True{}} <> otherwise()

def blocks() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},11n},[S.Step{4n,5n,True{}}],True{}} <> then()

def typing() -> List<&2,S.Route>:
  S.Route{S.Either{S.TagIs{2n,True{},17n},S.TagIs{2n,True{},19n}},[S.Step{5n,10n,True{}}],False{}} <> blocks()

def naming() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},17n},L.names(),True{}} <> typing()

def binary() -> List<&2,S.Route>:
  S.Route{S.TagIs{2n,True{},19n},[S.Step{4n,8n,True{}}],True{}} <> naming()

def routes() -> List<&2,S.Route>:
  S.Route{S.Either{S.TagIs{2n,True{},18n},S.TagIs{2n,True{},19n}},[S.Step{4n,7n,True{}}],True{}} <> binary()

# The same check over source values. The values are the answers of the
# calls it makes. The two operands of arithmetic have their own, because
# the captured calls run with more bindings there.
def kept(+p: S.Policy,+s: S.Value,+kind: S.Value,+type_link: S.Value) -> S.Value:
  L.both(p,L.both(p,L.both(p,S.binary(S.SignedGe{},p,S.member(s,2n),S.word(0n)),L.equals(p,L.flag(p,s,8n),0n)),
    L.equals(p,S.widen32(kind),10n)),S.binary(S.SignedLt32{},p,type_link,S.word(0n)))

def numeric_op(+p: S.Policy,+op: S.Value) -> S.Value:
  L.either(p,L.either(p,L.either(p,L.either(p,L.equals(p,op,21n),L.equals(p,op,22n)),L.equals(p,op,23n)),L.equals(p,op,24n)),L.equals(p,op,25n))

def kind_of(+r: S.Value,+i: S.Value) -> S.Value:
  S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,i,S.word(10n)))

type Answers is Data:
  Of{last: S.Value, right: S.Value, third: S.Value, left: S.Value, first: S.Value, second: S.Value, whole: S.Value}

type Types is Data:
  Asked{own: S.Value, left: S.Value, right: S.Value}

def arithmetics(+p: S.Policy,+r: S.Value,+n: S.Value,t: Types,first: S.Value,second: S.Value,whole: S.Value) -> S.Value:
  match t:
    case Asked{+t,+tl,+tr}:
      S.seq(kind_of(r,L.child(n,7n)),S.seq(kind_of(r,L.child(n,8n)),
        S.choose(S.invert(F.float(p,t)),whole,L.both(p,L.either(p,Sc.whole(p,tl),first),L.either(p,Sc.whole(p,tr),second)))))

def rest(+p: S.Policy,+r: S.Value,+n: S.Value,+t: Types,a: Answers) -> S.Value:
  match a:
    case Of{last,right,third,left,first,second,whole}:
      +kind = L.child(n,2n)
      S.choose(L.both(p,L.equals(p,kind,11n),S.binary(S.Ne{},p,S.binary(S.BitAnd{64n},p,S.member(n,1n),S.word(64n)),S.word(0n))),last,
      S.choose(L.both(p,L.equals(p,kind,27n),S.binary(S.SignedGe32{},p,S.member(n,9n),S.word(0n))),L.both(p,right,third),
      S.choose(L.both(p,L.equals(p,kind,18n),L.equals(p,S.member(n,0n),22n)),left,
      S.choose(L.both(p,L.equals(p,kind,19n),numeric_op(p,S.member(n,0n))),arithmetics(p,r,n,t,first,second,whole),S.bit(False{})))))

def named(+p: S.Policy,+r: S.Value,+s: S.Value,value: S.Value,rest: S.Value) -> S.Value:
  S.seq(s,S.seq(S.member(s,2n),S.choose(kept(p,s,L.column(r,s,2n),L.column(r,s,7n)),value,rest)))

def kinds(+p: S.Policy,+n: S.Value,+t: S.Value,name: S.Value,rest: S.Value) -> S.Value:
  +kind = L.child(n,2n)
  S.choose(L.either(p,L.equals(p,kind,13n),L.equals(p,kind,12n)),S.bit(True{}),
    S.choose(L.both(p,L.both(p,L.equals(p,kind,17n),S.binary(S.SignedGe32{},p,S.member(n,11n),S.word(0n))),F.float(p,t)),name,rest))

# One call with the answers of its recursive calls left open.
def turned(on: Bool,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value,+t: S.Value,value: S.Value,+u: Types,+a: Answers,+w: Types,+b: Answers) -> S.Value:
  +n = L.row(r,4n,i)
  +s = L.row(r,11n,L.child(n,11n))
  S.seq(r,S.seq(i,S.seq(d,L.guard(on,L.requires(routes(),r,i,d),
    L.stops(p,i,d,n,kinds(p,n,t,named(p,r,s,value,rest(p,r,n,u,a)),rest(p,r,n,w,b)))))))

# The entry conditions that a caller checks: those of the type query and
# the integer check, and that of the calls the check makes to itself.
def asks(+on: F.Checks,+p: S.Policy,+r: S.Value,+n: S.Value) -> Types:
  +o = F.on_types(on)
  Asked{F.asked(o,p,r,L.child(n,10n)),F.asked(o,p,r,S.widen32(kind_of(r,L.child(n,7n)))),F.asked(o,p,r,S.widen32(kind_of(r,L.child(n,8n))))}

# The integer check always gets m calls.
def trial(+on: F.Checks,+m: Nat,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  match n:
    case 0n: S.seq(r,S.seq(i,S.seq(d,L.guard(F.on_calls(on),L.requires(routes(),r,i,d),S.Fault{}))))
    case 1n+ +k:
      +e = L.next(d,p)
      +v = L.row(r,4n,i)
      +s = L.row(r,11n,L.child(v,11n))
      +x = trial(on,m,k,p,r,L.child(v,7n),e)
      +y = trial(on,m,k,p,r,L.child(v,8n),e)
      +a : Answers = Of{trial(on,m,k,p,r,L.child(v,5n),e),y,trial(on,m,k,p,r,L.child(v,9n),e),x,x,y,L.trial(F.on_types(on),m,p,r,i,e)}
      +t = asks(on,p,r,v)
      turned(F.on_calls(on),p,r,i,d,F.asked(F.on_types(on),p,r,L.child(v,10n)),trial(on,m,k,p,r,S.widen32(L.column(r,s,8n)),e),t,a,t,a)

def walk(+m: Nat,n: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+d: S.Value) -> S.Value:
  trial(F.none(),m,n,p,r,i,d)

# The part of a call that depends on its row and the next depth.
def part(+on: F.Checks,+m: Nat,+k: Nat,+p: S.Policy,+r: S.Value,+i: S.Value,+e: S.Value,+v: S.Value) -> S.Value:
  +s = L.row(r,11n,L.child(v,11n))
  +x = trial(on,m,k,p,r,L.child(v,7n),e)
  +y = trial(on,m,k,p,r,L.child(v,8n),e)
  +a : Answers = Of{trial(on,m,k,p,r,L.child(v,5n),e),y,trial(on,m,k,p,r,L.child(v,9n),e),x,x,y,L.trial(F.on_types(on),m,p,r,i,e)}
  +other = rest(p,r,v,asks(on,p,r,v),a)
  S.seq(v,kinds(p,v,F.asked(F.on_types(on),p,r,L.child(v,10n)),named(p,r,s,trial(on,m,k,p,r,S.widen32(L.column(r,s,8n)),e),other),other))
