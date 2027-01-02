import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOffset.bend as O

law complement:
  for +x: Nat
  for valid: Z.Below(x,Z.weight(32n))
  {Model.run(x) == S.word(O.expected(32n,x)) : S.Value}

# The entry test accepts every representable input and yields the same answer.
law all_inputs:
  for +x: Nat
  for valid: Z.Below(x,Z.weight(32n))
  {S.choose(G.eval(Requires.entry(),C.inputs(x),S.Exact{}),Model.run(x),S.Fault{}) ==
   S.word(O.expected(32n,x)) : S.Value}
