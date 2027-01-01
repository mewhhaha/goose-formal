import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Entry
import ./Semantics.bend as S

def Rows() -> Data: List<&2,List<&2,Nat>>

def result(xs: Rows(), epoch: Nat, a: Nat) -> S.Atom:
  S.Pair{S.Word{a},S.Field{9n,S.Table{xs},S.Field{45n,S.Word{epoch},S.EmptyRecord{}}}}

def cell(xs: Rows(), i: Nat, k: Nat) -> Nat:
  S.cell(S.row_at(xs,i),k)

# The parent link is column 1. Only chain_epoch (33) and
# chain_recursive (34) may change, even on a long uncached prefix.
def Preserved(+xs: Rows(), +ys: Rows()) -> Type:
  {S.rows(xs) == S.rows(ys) : Nat} &
  (@+i:Nat -> @+k:Nat -> @+p:{Nat.is_eq(33n,k) == False{} : Bool} ->
    @+q:{Nat.is_eq(34n,k) == False{} : Bool} -> {cell(xs,i,k) == cell(ys,i,k) : Nat})

law preserves:
  for +xs: Rows()
  for +epoch: Nat
  for +frame: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,epoch,frame),S.Exact{}) == S.bit(True{}) : S.Value}
  (&a:Nat -> (&ys:Rows() -> ({M.run(xs,epoch,frame) == S.Good{result(ys,epoch,a)} : S.Value} & Preserved(xs,ys))))
