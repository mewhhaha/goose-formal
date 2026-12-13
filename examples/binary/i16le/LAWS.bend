import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Endian.bend as E

law little_endian:
  for xs: List<&2, Nat>
  for pos: Nat
  {Model.run(xs, pos) == S.Good{E.narrow(16n, E.read(True{}, 2n, xs, pos))} : S.Value}
