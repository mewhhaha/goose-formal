import Base
import ./Model.bend as Model
import ./Compiler.bend as T

def expected(+i: Nat) -> Bool:
  T.integer(T.primitive(i))

law integer_ids:
  for i: Nat
  {Model.run(i) == Some{expected(i)} : Maybe<&2, Bool>}
