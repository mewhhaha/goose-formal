import Base
import ./Model.bend as Model
import ./Compiler.bend as T
import ./Semantics.bend as S

def expected(+i: Nat) -> Nat:
  T.bits(T.primitive(i))

law integer_width:
  for i: Nat
  {Model.run(i) == S.word(expected(i)) : S.Value}
