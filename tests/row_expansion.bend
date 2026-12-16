import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./NodeWrites.bend as N

# The nested operation_type updates the second row before returning its
# index. The outer call then changes the link and flag on the first row.
def expected(+xs: List<&2,List<&2,Nat>>, value: Nat, ty: Nat, +token: Nat) -> S.Value:
  +n : S.Cell = S.Ones{32n}
  head : List<&2,S.Cell> = [S.Scalar{0n},S.PowerCell{34n},S.Scalar{45n},N.low(token),
    n,n,n,N.low(value),N.low(1n+S.rows(xs)),n,n,n,n,n]
  S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(S.extend_cells(xs,head),N.typed(ty,token))}}}

def expansion(+xs: List<&2,List<&2,Nat>>, +value: Nat, +ty: Nat, +token: Nat,
              record: Nat, data0: Nat, header0: Nat, m: Nat) ->
  {W.run(T.code(),T.inputs(xs,value,ty,token,record,data0,header0),m) == expected(xs,value,ty,token) : S.Value}:
  {==}
