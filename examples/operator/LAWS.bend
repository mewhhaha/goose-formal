import Base
import ./Model.bend as Model
import ./Compiler.bend as T
import ./Semantics.bend as S

def expected(+i: Nat) -> Nat:
  T.operation(T.update(i), i)

law assignment_operation:
  for i: Nat
  {Model.run(i) == S.word(expected(i)) : S.Value}
