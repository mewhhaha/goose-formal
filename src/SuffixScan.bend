import Base
import ./DecimalScan.bend as D
import ./Semantics.bend as S

# The unit letters of a size. Each one stands for a fixed shift.
type Letter is Data:
  Absent{}
  Kilo{}
  Mega{}
  Giga{}
  Tera{}

def shift(l: Letter) -> Nat:
  match l:
    case Absent{}: 0n
    case Kilo{}: 10n
    case Mega{}: 20n
    case Giga{}: 30n
    case Tera{}: 40n

# A size with an optional unit, on the values of its locals. The end moves
# back over the letters, and the rest must be a number.
def less(+p: S.Policy, +v: S.Value) -> S.Value:
  S.calculate(S.Minus{},False{},p,v,S.word(1n))

def last(+p: S.Policy, +xs: S.Value, +end: S.Value) -> S.Value:
  S.apply(~S.index,xs,less(p,end))

def either(+p: S.Policy, +x: S.Value, +a: Nat, +b: Nat) -> S.Value:
  S.binary(S.Or{},p,S.binary(S.Eq{},p,x,S.word(a)),S.binary(S.Eq{},p,x,S.word(b)))

def trimmed(+p: S.Policy, +xs: S.Value, +n: S.Value) -> S.Value:
  S.choose(S.binary(S.And{},p,S.binary(S.SignedGt{},p,n,S.word(0n)),either(p,last(p,xs,n),66n,98n)),less(p,n),n)

def unit(+p: S.Policy, +x: S.Value) -> S.Value:
  S.choose(either(p,x,75n,107n),S.word(10n),S.choose(either(p,x,77n,109n),S.word(20n),
    S.choose(either(p,x,71n,103n),S.word(30n),S.choose(either(p,x,84n,116n),S.word(40n),S.word(0n)))))

def shorter(+p: S.Policy, +end: S.Value, +shift: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},p,shift,S.word(0n)),less(p,end),end)

def none() -> S.Value:
  S.apply(~S.pair,S.word(0n),S.bit(False{}))

def count(+p: S.Policy, +shift: S.Value) -> S.Value:
  S.apply(~S.narrow,S.word(6n),S.checked_signed(p,6n,shift))

def judge(+p: S.Policy, +shift: S.Value, +r: S.Value) -> S.Value:
  +n = S.first(r)
  +ok = S.second(r)
  S.seq(r,S.seq(n,S.seq(ok,S.choose(
    S.binary(S.Or{},p,S.invert(ok),S.binary(S.SignedGt{},p,n,S.apply(~S.shr_signed,S.boundary(False{},63n),count(p,shift)))),
    none(),S.apply(~S.pair,S.binary(S.ShiftLeft{64n},p,n,count(p,shift)),S.bit(True{}))))))

# The trips are fixed before the text is known. One per byte and one more
# are enough.
def trial(+k: Nat, +p: S.Policy, +text: S.Value) -> S.Value:
  +z = S.word(0n)
  S.seq(text,D.close(p,S.length(text),S.seq(text,D.trip(k,p,text,z,z,z))))

def number(+p: S.Policy, +text: S.Value) -> S.Value:
  trial(S.visits(text),p,text)

def front(+xs: S.Value, +end: S.Value) -> S.Value:
  S.apply(~S.subview,xs,S.apply(~S.pair,S.word(0n),end))

def ranged(+p: S.Policy, +xs: S.Value, +end: S.Value, +shift: S.Value) -> S.Value:
  S.choose(S.binary(S.Or{},p,S.binary(S.Eq{},p,end,S.word(0n)),S.binary(S.SignedGt{},p,end,S.word(18n))),none(),
    judge(p,shift,number(p,front(xs,end))))

def scaled(+p: S.Policy, +xs: S.Value, +end: S.Value, +shift: S.Value) -> S.Value:
  +rest = shorter(p,end,shift)
  S.seq(shift,S.seq(rest,ranged(p,xs,rest,shift)))

def suffix(+p: S.Policy, +xs: S.Value, +end: S.Value) -> S.Value:
  +x = last(p,xs,end)
  S.choose(S.binary(S.Eq{},p,end,S.word(0n)),none(),S.seq(x,scaled(p,xs,end,unit(p,x))))

def size(+p: S.Policy, +xs: S.Value) -> S.Value:
  +end = trimmed(p,xs,S.length(xs))
  S.seq(end,suffix(p,xs,end))
