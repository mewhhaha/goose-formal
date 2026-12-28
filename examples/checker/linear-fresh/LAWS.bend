import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Entry
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def record(xs: Rows()) -> S.Atom:
  S.Field{116n,S.Table{xs},S.EmptyRecord{}}

def cell(xs: Rows(), i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

# The read cursor advances every round. The write cursor advances only
# when we keep a value. Trim the unused suffix after the last read.
def compact(left: Nat, +xs: Rows(), +node: Nat, +read: Nat, +write: Nat) -> Rows():
  match left:
    case 0n:
      Bool.pick(Rows(),Cmp.is_gt(Z.compare(S.rows(xs),write)),S.kept_rows(write,xs),xs)
    case 1n++tail:
      +value = cell(xs,read)
      Bool.pick(Rows(),Nat.is_ne(value,node),
        compact(tail,S.replaced(xs,write,0n,value),node,1n+read,1n+write),
        compact(tail,xs,node,1n+read,write))

def output(+xs: Rows(), +node: Nat) -> S.Atom:
  record(Bool.pick(Rows(),Cmp.is_lt(Z.compare(node,0n)),xs,
    Bool.pick(Rows(),Nat.is_eq(S.rows(xs),0n),xs,compact(S.rows(xs),xs,node,0n,0n))))

law compacted:
  for +xs: Rows()
  for +node: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,node),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,node) == S.Good{output(xs,S.bits64(node))} : S.Value}
