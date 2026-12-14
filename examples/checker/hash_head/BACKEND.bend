import Base
import ./Bits.bend as B
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Tables.bend as T
import ./Target.bend as Target

# The direct build includes an explicit bounds check. Both builds
# still check the actual load. The empty branch never reads a row.
def branch(+empty: Bool, +order: Cmp, +checks: Nat, +value: Nat) ->
  {S.choose(S.bit(Bool.not(empty)),
     Q.load(checks,order,S.word(B.extend(31n,32n,value))),S.boundary(True{},0n)) ==
   S.choose(S.bit(empty),S.boundary(True{},0n),S.widen32(S.within(Cmp.is_lt(order),S.word(value)))) : S.Value}:
  match empty order checks:
    case True{} _ _:
      {==}
    case False{} LT{} 0n:
      {==}
    case False{} LT{} 1n+n:
      {==}
    case False{} EQ{} 0n:
      {==}
    case False{} EQ{} 1n+n:
      {==}
    case False{} GT{} 0n:
      {==}
    case False{} GT{} 1n+n:
      {==}

def Target.execution(xs,hash,record,data,m):
  +xs = xs
  +n = S.rows(xs)
  +i = B.masked(64n,S.bits64(hash),S.difference(64n,n,1n))
  branch(Nat.is_eq(n,0n),Nat.cmp(i,n),T.checks(Target.code()),S.cell(S.row_at(xs,i),0n))
