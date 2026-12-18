import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M

# A storage path ends at a name or a unary dereference. Only a
# member or an index can lead to another candidate on the left.
def follow(+kind: Nat) -> Bool:
  Bool.or(Nat.is_eq(kind,21n),Nat.is_eq(kind,22n))

def hit(+kind: Nat, token: Nat) -> Bool:
  Bool.or(Nat.is_eq(kind,17n),Bool.and(Nat.is_eq(kind,18n),Nat.is_eq(token,23n)))

def decide(+kind: Nat, token: Nat, more: S.Value) -> S.Value:
  Bool.pick(S.Value,hit(kind,token),S.bit(True{}),
    Bool.pick(S.Value,follow(kind),more,S.bit(False{})))

def step(negative: Bool, inside: Bool, +row: List<&2,Nat>, more: S.Value) -> S.Value:
  Bool.pick(S.Value,negative,S.bit(False{}),
    S.within(inside,decide(D.wide(S.cell(row,2n)),S.cell(row,0n),more)))

def link(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  D.wide(D.value(xs,i,7n))

def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      step(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i),scan(k,xs,link(xs,i)))

def result(+xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  scan(1n+S.rows(xs),xs,i)

law storage:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(xs,i) == S.predicate(result(xs,i)) : Maybe<&2,Bool>}
