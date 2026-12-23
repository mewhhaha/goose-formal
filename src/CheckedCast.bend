import Base
import ./Bits.bend as B
import ./Narrowing.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# An entry condition that evaluates an expression and finds that its
# value fits an i32 also rules out every overflow inside the expression.
def fits(+v: S.Value) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.narrow,S.word(32n),v)),v)

def same(+x: Nat) -> Bool:
  Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)

def accept(ok: Bool, +x: Nat, allowed: T.Active(S.bit(ok))) ->
  {S.within(ok,S.word(x)) == S.word(x) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: match allowed:

def kept(ok: Bool, +v: S.Value, allowed: T.Active(S.bit(ok))) -> {S.within(ok,v) == v : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: match allowed:

def exact(ok: Bool, +n: Nat, allowed: T.Active(S.bit(ok))) -> {S.checked(ok,n) == S.word(n) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: match allowed:

# A comparison of an expression with itself fails only on overflow.
def defined(ok: Bool, +n: Nat, allowed: T.Active(S.binary(S.Eq{},S.Exact{},S.checked(ok,n),S.checked(ok,n)))) ->
  {S.checked(ok,n) == S.word(n) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: match allowed:

def cast(+x: Nat, allowed: T.Active(fits(S.word(x)))) ->
  {S.cast32(S.Exact{},S.word(x)) == S.word(B.low(32n,x)) : S.Value}:
  %Equal.sym(Bool,S.fits32(S.word(x)),same(x),N.signed32(x)) :
    {S.within(_,S.word(B.low(32n,x))) == S.word(B.low(32n,x)) : S.Value}
  accept(same(x),B.low(32n,x),allowed)

def checked(ok: Bool, +x: Nat, allowed: T.Active(fits(S.checked(ok,x)))) ->
  {S.cast32(S.Exact{},S.checked(ok,x)) == S.word(B.low(32n,x)) : S.Value}:
  match ok:
    case True{}: cast(x,allowed)
    case False{}: match allowed:

# A 64-bit base plus a 32-bit offset that was itself computed.
def offset(+base: Nat, +low: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.word(base),S.widen32(low))

def total(+base: Nat, +low: Nat) -> Nat:
  B.low(32n,S.sum(64n,base,B.extend(31n,32n,low)))

def plain(+base: Nat, +low: Nat, allowed: T.Active(fits(offset(base,S.word(low))))) ->
  {S.cast32(S.Exact{},offset(base,S.word(low))) == S.word(total(base,low)) : S.Value}:
  +n = B.extend(31n,32n,low)
  checked(S.safe(S.Plus{},63n,base,n),S.sum(64n,base,n),allowed)

def once(ok: Bool, +base: Nat, +low: Nat, allowed: T.Active(fits(offset(base,S.checked(ok,low))))) ->
  {S.cast32(S.Exact{},offset(base,S.checked(ok,low))) == S.word(total(base,low)) : S.Value}:
  match ok:
    case True{}: plain(base,low,allowed)
    case False{}: match allowed:

def less(+v: S.Value, +k: Nat) -> S.Value:
  S.calculate_at(31n,S.Minus{},False{},S.Exact{},v,S.word(k))

def twice(ok: Bool, +base: Nat, +low: Nat, +k: Nat,
          allowed: T.Active(fits(offset(base,less(S.checked(ok,low),k))))) ->
  {S.cast32(S.Exact{},offset(base,less(S.checked(ok,low),k))) == S.word(total(base,S.difference(32n,low,k))) : S.Value}:
  match ok:
    case True{}: once(S.safe(S.Minus{},31n,low,k),base,S.difference(32n,low,k),allowed)
    case False{}: match allowed:

# An encoded negative number c stands for the offset -c - k.
def negated(+base: Nat, +c: Nat, +k: Nat,
            allowed: T.Active(fits(offset(base,less(less(S.word(0n),c),k))))) ->
  {S.cast32(S.Exact{},offset(base,less(less(S.word(0n),c),k))) ==
    S.word(total(base,S.difference(32n,S.difference(32n,0n,c),k))) : S.Value}:
  twice(S.safe(S.Minus{},31n,0n,c),base,S.difference(32n,0n,c),k,allowed)

def positive(sign: Bool, +x: Nat, allowed: T.Active(S.bit(Cmp.is_ge(Z.order(sign,False{},x,0n))))) ->
  T.Active(S.bit(Bool.not(sign))):
  match sign:
    case True{}: match allowed:
    case False{}: Unit{}
