import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

# The cast names the original value and the newly appended type node.
def fields(value: Nat, token: Nat, right: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  [S.Scalar{45n},N.low(token),n,n,n,N.low(value),N.low(right),n,n,n,n,n]

def marked(+xs: List<&2,List<&2,Nat>>, value: Nat, ty: Nat, +token: Nat, bits: Nat) -> S.Atom:
  cast : List<&2,S.Cell> = S.Scalar{0n} <> S.PowerCell{bits} <> fields(value,token,1n+S.rows(xs))
  S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(S.extend_cells(xs,cast),N.typed(ty,token))}}

def answer(xs: List<&2,List<&2,Nat>>, value: Nat, ty: Nat, token: Nat) -> S.Atom:
  marked(xs,value,ty,token,34n)

law expansion:
  for +xs: List<&2,List<&2,Nat>>
  for +value: Nat
  for +ty: Nat
  for +token: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,value,ty,token),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,value,ty,token) == S.Good{answer(xs,value,ty,token)} : S.Value}
