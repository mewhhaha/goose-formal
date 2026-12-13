import Base
import ./Model.bend as Model
import ./Compiler.bend as T

def expected(+i: Nat) -> Bool:
  T.floating(T.primitive(i))

law float_ids:
  for i: Nat
  {Model.run(i) == Some{expected(i)} : Maybe<&2, Bool>}
