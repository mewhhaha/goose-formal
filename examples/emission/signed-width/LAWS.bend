import Base
import ./Sleb.bend as T
import ./Model.bend as Model
import ./Semantics.bend as S

def size(+x: Nat) -> Nat:
  S.count(T.bytes(x))

# Exact number of bytes appended by wb_s for the same argument.
law exact:
  for +x: Nat
  {Model.run(x) == S.word(size(x)) : S.Value}
