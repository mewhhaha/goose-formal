import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./NodeWrites.bend as N
import ./Bits.bend as B

# The left and right links of the first row refer to the two identifiers
# appended after it. Keep F_SYNTHETIC compact until materialization.
def flagged(base: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  [S.Scalar{0n},S.PowerCell{34n},S.Scalar{22n},N.low(base),n,n,n,n,n,n,n,n,n,n]

def expected(+xs: List<&2,List<&2,Nat>>, +base: Nat, key: Nat) -> S.Value:
  +a = flagged(base)
  +b = N.empty(17n,base)
  +left = N.put(a,7n,B.low(32n,1n+S.rows(xs)))
  +i : Nat = 2n+S.rows(xs)
  head = N.put(left,8n,B.low(32n,i))
  S.Good{S.Pair{S.Word{S.rows(xs)},S.Table{S.extend_cells(S.extend_cells(S.extend_cells(xs,head),b),N.empty(17n,key))}}}

def operation_index(+xs: List<&2,List<&2,Nat>>, +base: Nat, +key: Nat, record: Nat, data0: Nat, header0: Nat, m: Nat) ->
  {W.run(T.code(),T.inputs(xs,base,key,record,data0,header0),m) == expected(xs,base,key) : S.Value}:
  {==}
