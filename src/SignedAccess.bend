import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q

# A successful pair of signed comparisons also justifies an unsigned
# table access. A length with its sign bit set admits no such index.
def valid(lo: Cmp, hi: Cmp) -> Bool:
  Bool.and(Cmp.is_ge(lo),Cmp.is_lt(hi))

def inside(+x: Nat, n: Nat) -> Bool:
  valid(Z.compare(x,0n),Z.compare(x,n))

def Covered(active: Bool, order: Cmp) -> Type:
  match active order:
    case False{} _: Unit
    case True{} LT{}: Unit
    case True{} _: Empty

def same(lo: Cmp, +hi: Cmp) -> Covered(valid(lo,hi),hi):
  match lo hi:
    case LT{} _: Unit{}
    case EQ{} LT{}: Unit{}
    case EQ{} EQ{}: Unit{}
    case EQ{} GT{}: Unit{}
    case GT{} LT{}: Unit{}
    case GT{} EQ{}: Unit{}
    case GT{} GT{}: Unit{}

def none(lo: Cmp, order: Cmp) -> Covered(valid(lo,GT{}),order):
  match lo:
    case LT{}: Unit{}
    case EQ{}: Unit{}
    case GT{}: Unit{}

def signs(+left: Bool, +right: Bool, +x: Nat, +n: Nat) ->
  Covered(valid(Z.order(left,False{},x,0n),Z.order(left,right,x,n)),Nat.cmp(x,n)):
  match left right:
    case True{} _: Unit{}
    case False{} True{}: none(Nat.cmp(x,0n),Nat.cmp(x,n))
    case False{} False{}: same(Nat.cmp(x,0n),Nat.cmp(x,n))

def covered(+x: Nat, +n: Nat) -> Covered(inside(x,n),Nat.cmp(x,n)):
  signs(Z.high(63n,x),Z.high(63n,n),x,n)

def positive(lo: Cmp, hi: Cmp) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(lo)),S.bit(Cmp.is_lt(hi)))

def negative(lo: Cmp, hi: Cmp) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(lo)),S.bit(Cmp.is_ge(hi)))

def reject(+lo: Cmp, +hi: Cmp, +yes: S.Value, +no: S.Value) ->
  {S.choose(negative(lo,hi),no,yes) == S.choose(S.bit(valid(lo,hi)),yes,no) : S.Value}:
  match lo hi:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

# The code generator can invert either test to make the failing arm fall through.
def guard(lo: Cmp, hi: Cmp, yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(lo)),no,S.choose(S.bit(Bool.not(Cmp.is_ge(hi))),yes,no))

def guard_ok(+lo: Cmp, +hi: Cmp, +yes: S.Value, +no: S.Value) ->
  {guard(lo,hi,yes,no) == S.choose(S.bit(valid(lo,hi)),yes,no) : S.Value}:
  match lo hi:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def allow(lo: Cmp, hi: Cmp, yes: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(lo)),S.choose(S.bit(Bool.not(Cmp.is_lt(hi))),S.bit(False{}),yes),S.bit(False{}))

def allow_ok(+lo: Cmp, +hi: Cmp, +yes: S.Value) ->
  {allow(lo,hi,yes) == S.choose(S.bit(valid(lo,hi)),yes,S.bit(False{})) : S.Value}:
  match lo hi:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}

def safe_load(+active: Bool, +order: Cmp, +v: S.Value, +no: S.Value, ok: Covered(active,order)) ->
  {S.choose(S.bit(active),Q.load(1n,order,v),no) == S.choose(S.bit(active),v,no) : S.Value}:
  match active order:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: match ok:
    case True{} GT{}: match ok:
