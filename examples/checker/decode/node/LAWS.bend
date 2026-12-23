import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./CheckedCast.bend as K
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# Minus one means that there is no node. A nonnegative code counts from
# the first base. Code -2 is the first node after the second base, -3 the
# next one, and so on. Both sums are taken in i64 and fit an i32.
def none(+c: Nat) -> Bool:
  B.matches(B.expand([127n,127n,127n,127n,15n],32n),c)

def fresh(+c: Nat) -> Nat:
  S.difference(32n,S.difference(32n,0n,c),2n)

def decoded(+c: Nat, +mod: Nat, +synth: Nat) -> S.Value:
  S.choose(S.bit(none(c)),S.literal32([127n,127n,127n,127n,15n]),
    S.choose(S.bit(Cmp.is_ge(Z.compare32(c,0n))),S.word(K.total(mod,c)),S.word(K.total(synth,fresh(c)))))

law decode:
  for +c: Nat
  for +mod: Nat
  for +synth: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(c,mod,synth),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(c,mod,synth) == decoded(c,S.bits64(mod),S.bits64(synth)) : S.Value}
