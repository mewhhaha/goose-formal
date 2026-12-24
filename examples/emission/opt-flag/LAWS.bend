import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Model.bend as Model

# " -O0", " -O1" or " -O2"
def flag(digit: Nat) -> List<&2,Nat>:
  [32n,45n,79n,digit]

def level(+opt: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_eq(opt,0n),48n,Bool.pick(Nat,Nat.is_eq(opt,1n),49n,50n))

# Every level other than zero and one means two.
law emit:
  for +xs: List<&2,Nat>
  for +opt: Nat
  {Model.run(xs,opt) == S.Good{S.Buffer{xs,flag(level(opt))}} : S.Value}
