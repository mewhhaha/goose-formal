import Base
import ./Bits.bend as B
import ./Width.bend as X
import ./Model.bend as Model
import ./Semantics.bend as S

def size(+x: Nat) -> Nat:
  X.local_size(B.low(64n,x))

# One opcode plus the unsigned local index. On negative inputs the
# compiler takes the first fast path and returns two.
law exact:
  for +x: Nat
  {Model.run(x) == S.word(size(x)) : S.Value}
