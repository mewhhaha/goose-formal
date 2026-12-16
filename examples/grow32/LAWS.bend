import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def result(+xs: List<&2,Nat>, t: Nat) -> S.Atom:
  S.Buffer{xs,S.zero_rows(S.shortfall(S.count(xs),S.requested(S.bits64(t))))}

law grow_zero:
  for +xs: List<&2,Nat>
  for +t: Nat
  {Model.run(xs,t) == S.Good{result(xs,t)} : S.Value}
