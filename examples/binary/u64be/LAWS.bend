import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Endian.bend as E

law big_endian:
  for xs: List<&2, Nat>
  for pos: Nat
  {Model.run(xs, pos) == S.Good{E.read(False{}, 8n, xs, pos)} : S.Value}
