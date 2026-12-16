import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

# The two links refer to distinct identifiers in append order.
def head(bits: Nat, base: Nat, left: Nat, right: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  [S.Scalar{0n},S.PowerCell{bits},S.Scalar{22n},N.low(base),n,n,n,N.low(left),N.low(right),n,n,n,n,n]

def marked(bits: Nat, +xs: List<&2,List<&2,Nat>>, +base: Nat, key: Nat) -> S.Atom:
  node = head(bits,base,1n+S.rows(xs),2n+S.rows(xs))
  ids = S.extend_cells(S.extend_cells(xs,node),N.empty(17n,base))
  S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(ids,N.empty(17n,key))}}

def answer(xs: List<&2,List<&2,Nat>>, base: Nat, key: Nat) -> S.Atom:
  marked(34n,xs,base,key)

law index:
  for +xs: List<&2,List<&2,Nat>>
  for +base: Nat
  for +key: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,base,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,base,key) == S.Good{answer(xs,base,key)} : S.Value}
