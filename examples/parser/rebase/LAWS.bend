import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# A nonnegative index moves by the base. A negative index marks a missing
# link and stays as it is.
def moved(+index: Nat, +base: Nat) -> Nat:
  Bool.pick(Nat,Cmp.is_ge(Z.compare32(index,0n)),S.sum(32n,index,base),index)

law rebase:
  for +index: Nat
  for +base: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(index,base),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(index,base) == S.word(moved(index,base)) : S.Value}
