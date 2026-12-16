import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

# The member precedes the identifier. Its left link names the identifier.
def answer(+xs: List<&2,List<&2,Nat>>, base: Nat, field: Nat) -> S.Atom:
  +none : S.Cell = S.Ones{32n}
  member = N.fields(21n,field,0n,N.low(1n+S.rows(xs)),none,none,none,none)
  S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(S.extend_cells(xs,member),N.empty(17n,base))}}

law member:
  for +xs: List<&2,List<&2,Nat>>
  for +base: Nat
  for +field: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,base,field),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,base,field) == S.Good{answer(xs,base,field)} : S.Value}
