import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as R
import ./Semantics.bend as S

law shift:
  for +x: Nat
  for +count: Nat
  for ok: {G.eval(R.entry(),C.inputs(x,count),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(x,count) == S.word(B.low(64n,B.shift(count,x))) : S.Value}

law limit:
  for x: Nat
  {Model.run(x,64n) == S.Fault{} : S.Value}
