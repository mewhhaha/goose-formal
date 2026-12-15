import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# The in-memory array prefix stores the length. Slices and dynamic
# arrays have an eight-byte header. Limited arrays with a known count
# reserve at least one byte, even with no positive length width.
def width(slice: Bool, grow: Bool, shrink: Bool, variable: Bool, limited: Bool,
          count: Cmp, size: Cmp, +bytes: Nat) -> Nat:
  Bool.pick(Nat,Bool.or(Bool.or(slice,grow),shrink),8n,
    Bool.pick(Nat,variable,bytes,
      Bool.pick(Nat,Bool.and(limited,Cmp.is_ge(count)),Bool.pick(Nat,Cmp.is_gt(size),bytes,1n),0n)))

def prefix(+row: List<&2,Nat>) -> Nat:
  +array = S.cell(row,9n)
  +bytes = S.cell(row,11n)
  width(Nat.is_eq(S.cell(row,0n),6n),Nat.is_eq(array,3n),Nat.is_eq(array,4n),
    Nat.is_eq(array,1n),Nat.is_eq(array,2n),Z.compare(S.cell(row,2n),0n),Z.compare(bytes,0n),bytes)

law layout:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,id),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,id) == S.word(prefix(S.row_at(xs,id))) : S.Value}
