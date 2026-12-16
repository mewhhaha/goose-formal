import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./PROOF.bend as P
import ./Target.bend as Target

def branch(+lo: Cmp, +hi: Cmp, +inside: Bool, +x: Nat, +root: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(lo)),S.choose(S.bit(Cmp.is_lt(hi)),
    S.choose(S.bit(inside),S.bit(Nat.is_eq(B.extend(31n,32n,x),root)),S.Fault{}),
    S.bit(False{})),S.bit(False{})) == P.test(lo,hi,inside,x,root) : S.Value}:
  match lo hi inside:
    case LT{} _ _: {==}
    case EQ{} LT{} True{}: {==}
    case EQ{} LT{} False{}: {==}
    case GT{} LT{} True{}: {==}
    case GT{} LT{} False{}: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}

def Target.execution(xs,i,root,ptr,m):
  +xs = xs
  +i = i
  +n = S.rows(xs)
  branch(Z.compare(i,0n),Z.compare(i,n),Nat.is_lt(i,n),S.cell(S.row_at(xs,i),0n),root)
