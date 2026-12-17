import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

# Only a function type (TY_FN) contributes its element. Invalid and
# negative type IDs denote TYPE_VOID. The node itself must be present.
def select(neg: Bool, huge: Bool, inside: Bool, is_fn: Bool, element: Nat) -> Nat:
  Bool.pick(Nat,Bool.and(Bool.not(neg),Bool.and(Bool.not(huge),Bool.and(inside,is_fn))),element,0n)

def answer(+ys: List<&2,List<&2,Nat>>, +j: Nat) -> Nat:
  +n = S.rows(ys)
  +row = S.row_at(ys,j)
  select(Z.high(63n,j),Z.high(63n,n),Nat.is_lt(j,n),Nat.is_eq(S.cell(row,0n),10n),S.cell(row,1n))

def ty(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),10n)

def result(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),S.word(answer(ys,B.extend(31n,32n,ty(xs,i)))))

law lookup:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,ys,i) == result(xs,ys,i) : S.Value}
