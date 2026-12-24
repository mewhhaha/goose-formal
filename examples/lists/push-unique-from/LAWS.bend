import Base
import ./ArraySearch.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Req
import ./RowChoice.bend as Ch
import ./RowMatch.bend as F
import ./Semantics.bend as S

# Whether an element at the start index or after it equals the value.
def held(+res: List<&2,List<&2,Nat>>, +start: Nat, +packed: Nat) -> Bool:
  Ch.flag(F.first(S.rows(res),start,S.rows(res),res,A.unique(packed)))

# The array keeps its elements and gains the value at its end, but only
# if no element from the start index on was equal to it.
def pushed(+res: List<&2,List<&2,Nat>>, +start: Nat, +packed: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,held(res,start,packed),res,S.extend_cells(res,[S.Scalar{packed}]))

law push_unique:
  for +res: List<&2,List<&2,Nat>>
  for +start: Nat
  for +packed: Nat
  for ok: {G.eval(Req.entry(),C.inputs(res,start,packed),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(res,start,packed) == S.put(0n,S.table(pushed(res,S.bits64(start),S.bits64(packed))),S.blank()) : S.Value}
