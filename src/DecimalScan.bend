import Base
import ./Semantics.bend as S

# The loop of a decimal reader on the values of its four locals: bytes,
# starting position, cursor and accumulated value. The policy selects
# either the checked source or the wrapping instructions.
def byte(+xs: S.Value, +v: S.Value) -> S.Value:
  S.apply(~S.index,xs,v)

def test(+p: S.Policy, +xs: S.Value, +v: S.Value) -> S.Value:
  S.binary(S.And{},p,S.binary(S.And{},p,S.binary(S.SignedLt{},p,v,S.length(xs)),
    S.binary(S.Ge{},p,byte(xs,v),S.word(48n))),S.binary(S.Le{},p,byte(xs,v),S.word(57n)))

def digit(+p: S.Policy, +xs: S.Value, +v: S.Value) -> S.Value:
  S.widen_unsigned(S.binary(S.WrapSub{8n},p,byte(xs,v),S.word(48n)))

def over(+p: S.Policy, +n: S.Value, +d: S.Value) -> S.Value:
  S.binary(S.SignedGt{},p,n,S.binary(S.SignedDiv{False{}},p,
    S.calculate(S.Minus{},False{},p,S.boundary(False{},63n),d),S.word(10n)))

def grown(+p: S.Policy, +n: S.Value, +d: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},p,S.binary(S.SignedMul{False{}},p,n,S.word(10n)),d)

def moved(+p: S.Policy, +v: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},p,v,S.word(1n))

def out(n: S.Value, ok: Bool, v: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.pair,n,S.bit(ok)),v)

def finish(+p: S.Policy, +start: S.Value, +v: S.Value, +n: S.Value) -> S.Value:
  S.choose(S.binary(S.Eq{},p,v,start),out(S.word(0n),False{},v),out(n,True{},v))

def step(+p: S.Policy, +xs: S.Value, +start: S.Value, +v: S.Value, +n: S.Value, tail: S.Value) -> S.Value:
  +d = digit(p,xs,v)
  S.choose(test(p,xs,v),
    S.seq(d,S.choose(over(p,n,d),out(S.word(0n),False{},v),S.seq(grown(p,n,d),S.seq(moved(p,v),tail)))),
    finish(p,start,v,n))

def trip(fuel: Nat, +p: S.Policy, +xs: S.Value, +start: S.Value, +v: S.Value, +n: S.Value) -> S.Value:
  match fuel:
    case 0n: S.Fault{}
    case 1n+k: step(p,xs,start,v,n,trip(k,p,xs,start,moved(p,v),grown(p,n,digit(p,xs,v))))

# A caller that requires the reader to stop exactly at the end.
def close(+p: S.Policy, +len: S.Value, +r: S.Value) -> S.Value:
  +n = S.first(S.first(r))
  +ok = S.second(S.first(r))
  S.seq(r,S.seq(S.second(r),S.seq(S.first(r),S.seq(n,S.seq(ok,
    S.apply(~S.pair,n,S.binary(S.And{},p,ok,S.binary(S.Eq{},p,S.second(r),len))))))))
