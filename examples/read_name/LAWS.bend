import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Scan.bend as N

# A valid field returns its longest nonzero prefix. An embedded NUL
# does not excuse a field that extends past the end of the input.
law name:
  for data: List<&2, Nat>
  for at: Nat
  for width: Nat
  {Model.run(data, at, width) == S.Good{N.expected(data, at, width)} : S.Value}
