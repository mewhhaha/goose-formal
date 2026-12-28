import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Entry
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def record(xs: Rows()) -> S.Atom:
  S.Field{174n,S.Table{xs},S.EmptyRecord{}}

def cell(xs: Rows(), i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

# The starting index can lie within the table or just past its last row.
# Stop at the first value that is at least the one being inserted.
def find(steps: Nat, +xs: Rows(), +at: Nat, +v: Nat) -> Nat:
  match steps:
    case 0n: at
    case 1n+t:
      Bool.pick(Nat,Nat.is_lt(at,S.rows(xs)),
        Bool.pick(Nat,Cmp.is_lt(Z.compare(cell(xs,at),v)),find(t,xs,1n+at,v),at),
        at)

# Move the suffix from right to left so a store cannot destroy the
# next source. The table already has its last, extra row.
def shift(last: Nat, +xs: Rows(), +at: Nat) -> Rows():
  match last:
    case 0n: xs
    case 1n++j:
      Bool.pick(Rows(),Nat.is_gt(1n+j,at),
        shift(j,S.replaced(xs,1n+j,0n,cell(xs,j)),at),xs)

def grow(xs: Rows(), v: Nat) -> Rows():
  S.extend_cells(xs,[S.Scalar{v}])

def insert(+xs: Rows(), +at: Nat, +v: Nat) -> Rows():
  Bool.pick(Rows(),Bool.and(Nat.is_lt(at,S.rows(xs)),Nat.is_eq(cell(xs,at),v)),
    xs,S.replaced(shift(S.rows(xs),grow(xs,v),at),at,0n,v))

def output(+xs: Rows(), start: Nat, +depth: Nat) -> S.Atom:
  record(Bool.pick(Rows(),Cmp.is_le(Z.compare(depth,0n)),xs,
    insert(xs,find(S.rows(xs),xs,start,depth),depth)))

law inserted:
  for +xs: Rows()
  for +start: Nat
  for +v: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,start,v),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,start,v) == S.Good{output(xs,S.bits64(start),S.bits64(v))} : S.Value}
