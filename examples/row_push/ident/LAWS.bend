import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

def inserted(+rows: List<&2,List<&2,Nat>>, kind: Nat, token: Nat) -> S.Atom:
  +none : S.Cell = S.Ones{32n}
  +zero : S.Cell = S.Scalar{0n}
  fields : List<&2,S.Cell> = [zero,zero,S.Scalar{B.low(32n,kind)},S.Scalar{B.low(32n,token)},
    none,none,none,none,none,none,none,none,none,none]
  S.Pair{S.Word{S.rows(rows)},S.Table{S.extend_cells(rows,fields)}}

law identifier:
  for +rows: List<&2,List<&2,Nat>>
  for +token: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(rows,token),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(rows,token) == S.Good{inserted(rows,17n,token)} : S.Value}
