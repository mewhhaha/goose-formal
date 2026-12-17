import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def expected(hit: Bool, cached: Nat, image: Bool, run: Bool, plain: Nat) -> Nat:
  Bool.pick(Nat,hit,cached,Bool.pick(Nat,image,24n,Bool.pick(Nat,run,32n,plain)))

law width:
  for +hit: Bool
  for +cached: Nat
  for +image: Bool
  for +run: Bool
  for +plain: Nat
  {Model.run(hit,cached,image,run,plain) == S.word(expected(hit,cached,image,run,plain)) : S.Value}
