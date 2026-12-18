import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Product.bend as P
import ./Semantics.bend as S

def width(wide: Bool) -> Nat:
  Bool.pick(Nat,wide,8n,4n)

law outcome:
  for +n: Nat
  for +wide: Bool
  {Model.run(n,wide) == S.checked(P.exact(S.bits64(n),width(wide)),S.multiply(64n,S.bits64(n),width(wide))) : S.Value}

law offset:
  for +n: Nat
  for +wide: Bool
  for ok: {G.eval(Requires.entry(),C.inputs(n,wide),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(n,wide) == S.word(S.multiply(64n,S.bits64(n),width(wide))) : S.Value}
