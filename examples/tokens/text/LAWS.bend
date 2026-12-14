import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Token.bend as T

# An invalid ID yields the empty literal. A present token yields exactly
# the borrowed [start,end) view, or faults for a malformed range.
law text:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(data,rows,i) == T.expected(data,rows,i) : S.Value}
