import Base
import ./Model.bend as Model
import ./Compiler.bend as T

def expected(+i: Nat) -> Bool:
  T.unsigned(T.primitive(i))

law unsigned_ids:
  for i: Nat
  {Model.run(i) == Some{expected(i)} : Maybe<&2, Bool>}
