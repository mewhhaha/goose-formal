import Base
import ./ArraySearch.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Req
import ./RowChoice.bend as Ch
import ./RowMatch.bend as F
import ./Semantics.bend as S

# Whether an element equals the value.
def held(+arr: List<&2,List<&2,Nat>>, +v: Nat) -> Bool:
  Ch.flag(F.first(S.rows(arr),0n,S.rows(arr),arr,A.unique(v)))

# The array keeps its elements and gains the value at its end, but only
# if no element was equal to it.
def pushed(+arr: List<&2,List<&2,Nat>>, +v: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,held(arr,v),arr,S.extend_cells(arr,[S.Scalar{v}]))

law push_unique:
  for +arr: List<&2,List<&2,Nat>>
  for +v: Nat
  for ok: {G.eval(Req.entry(),C.inputs(arr,v),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(arr,v) == S.put(0n,S.table(pushed(arr,v)),S.blank()) : S.Value}
