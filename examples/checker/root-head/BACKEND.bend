import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Query.bend as Q
import ./Target.bend as Target

def machine(+xs: List<&2,List<&2,Nat>>, +i: Nat, checks: Nat) -> S.Value:
  +n = S.rows(xs)
  +value = S.cell(S.row_at(xs,i),0n)
  S.choose(S.bit(Bool.not(Cmp.is_ge(Z.compare(i,n)))),
    Q.load(checks,Nat.cmp(i,n),S.word(B.extend(31n,32n,value))),S.boundary(True{},0n))

def source(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +n = S.rows(xs)
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,n))),S.boundary(True{},0n),
    S.widen32(S.within(Nat.is_lt(i,n),S.word(S.cell(S.row_at(xs,i),0n)))))

def branch(+past: Bool, +order: Cmp, +checks: Nat, +value: Nat) ->
  {S.choose(S.bit(Bool.not(past)),Q.load(checks,order,S.word(B.extend(31n,32n,value))),S.boundary(True{},0n)) ==
   S.choose(S.bit(past),S.boundary(True{},0n),S.widen32(S.within(Cmp.is_lt(order),S.word(value)))) : S.Value}:
  match past order checks:
    case True{} _ _: {==}
    case False{} LT{} 0n: {==}
    case False{} LT{} 1n+n: {==}
    case False{} EQ{} 0n: {==}
    case False{} EQ{} 1n+n: {==}
    case False{} GT{} 0n: {==}
    case False{} GT{} 1n+n: {==}

def load(+xs: List<&2,List<&2,Nat>>, +i: Nat, +checks: Nat) ->
  {machine(xs,i,checks) == source(xs,i) : S.Value}:
  +n = S.rows(xs)
  branch(Cmp.is_ge(Z.compare(i,n)),Nat.cmp(i,n),checks,S.cell(S.row_at(xs,i),0n))

def dispatch(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +sign: Cmp) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),machine(ys,j,1n),machine(xs,i,0n)) ==
   S.choose(S.bit(Cmp.is_ge(sign)),source(xs,i),source(ys,j)) : S.Value}:
  match sign:
    case LT{}: load(ys,j,1n)
    case EQ{}: load(xs,i,0n)
    case GT{}: load(xs,i,0n)

def Target.execution(xs,ys,id,r,d,e,m):
  +i = S.bits64(id)
  +j = S.difference(64n,S.difference(64n,0n,i),1n)
  dispatch(xs,ys,i,j,Z.compare(i,0n))
