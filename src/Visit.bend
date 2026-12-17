import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TableRoles.bend as R

def owner(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Atom:
  R.owner(xs,ys)

def miss(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{S.Pair{S.Word{0n},owner(xs,ys)}}

def hit(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  R.post(Nat.cmp(i,S.rows(xs)),Nat.cmp(i,S.rows(ys)),R.value(xs,i,1n),R.copied(xs,ys,i))

# A hit copies the original node key into its type and returns the
# original width. A negative successor exits without modifying either table.
def step(sign: Cmp, inside: Bool, found: Bool, hit: S.Value, miss: S.Value, next: S.Value) -> S.Value:
  Bool.pick(S.Value,Cmp.is_lt(sign),miss,S.within(inside,S.choose(S.bit(found),hit,next)))

def search(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +yes: S.Value, +no: S.Value) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      +row = S.row_at(xs,i)
      step(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(S.cell(row,0n),1n),yes,no,
        search(k,xs,S.cell(row,1n),yes,no))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  search(1n+S.rows(xs),xs,i,hit(xs,ys,i),miss(xs,ys))
