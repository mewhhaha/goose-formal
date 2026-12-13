import Base
import ./Model.bend as Model
import ./Compiler.bend as T

def expected(+i: Nat) -> Bool:
  T.numeric(T.primitive(i))

law numeric_ids:
  for i: Nat
  {Model.run(i) == Some{expected(i)} : Maybe<&2, Bool>}
