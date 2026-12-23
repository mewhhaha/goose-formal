import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./CheckedCast.bend as K
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# Minus one means that there is no scope and minus two names the
# function's own scope. A nonnegative code is already a scope. Code -3 is
# the first scope after the base, -4 the next one, and so on.
def none(+c: Nat) -> Bool:
  B.matches(B.expand([127n,127n,127n,127n,15n],32n),c)

def own(+c: Nat) -> Bool:
  B.matches(B.expand([126n,127n,127n,127n,15n],32n),c)

def fresh(+c: Nat) -> Nat:
  S.difference(32n,S.difference(32n,0n,c),3n)

def decoded(+c: Nat, +scope: Nat, +base: Nat) -> S.Value:
  S.choose(S.bit(none(c)),S.literal32([127n,127n,127n,127n,15n]),
    S.choose(S.bit(own(c)),S.word(B.low(32n,scope)),
      S.choose(S.bit(Cmp.is_ge(Z.compare32(c,0n))),S.word(c),S.word(K.total(base,fresh(c))))))

law decode:
  for +c: Nat
  for +scope: Nat
  for +base: Nat
  for allowed: {G.eval(Requires.entry(),C.inputs(c,scope,base),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(c,scope,base) == decoded(c,S.bits64(scope),S.bits64(base)) : S.Value}
