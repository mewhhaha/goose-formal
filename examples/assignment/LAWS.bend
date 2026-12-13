import Base
import ./Model.bend as Model
import ./Compiler.bend as T

def expected(+i: Nat) -> Bool:
  T.assignment(T.update(i))

law assignment_tokens:
  for i: Nat
  {Model.run(i) == Some{expected(i)} : Maybe<&2, Bool>}
