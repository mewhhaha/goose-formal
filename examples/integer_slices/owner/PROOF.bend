import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Guard.bend as H
import ./LAWS.bend as L
import ./Safety.bend as Safety

def test(lo: Cmp, hi: Cmp, inside: Bool, x: Nat, root: Nat) -> S.Value:
  active = S.binary(S.And{},S.Exact{},S.bit(Cmp.is_ge(lo)),S.bit(Cmp.is_lt(hi)))
  value = S.widen32(S.within(inside,S.word(x)))
  S.binary(S.And{},S.Exact{},active,S.binary(S.Eq{},S.Exact{},value,S.word(root)))

def guarded(+lo: Cmp, +hi: Cmp, +inside: Bool, +x: Nat, +root: Nat, ok: H.Covered(inside,lo,hi)) ->
  {S.predicate(test(lo,hi,inside,x,root)) ==
   Some{Bool.and(Bool.and(Cmp.is_ge(lo),Cmp.is_lt(hi)),Nat.is_eq(B.extend(31n,32n,x),root))} : Maybe<&2,Bool>}:
  match lo hi inside:
    case LT{} _ _: {==}
    case EQ{} LT{} False{}: match ok:
    case GT{} LT{} False{}: match ok:
    case EQ{} LT{} True{}: {==}
    case GT{} LT{} True{}: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}

def L.ownership(xs,i,root):
  +xs = xs
  +i = i
  +n = S.rows(xs)
  guarded(Z.compare(i,0n),Z.compare(i,n),Nat.is_lt(i,n),S.cell(S.row_at(xs,i),0n),root,H.covered(i,n))

def Safety.total(xs,i,root):
  +xs = xs
  +i = i
  +root = root
  (L.owns(xs,i,root),L.ownership(xs,i,root))
