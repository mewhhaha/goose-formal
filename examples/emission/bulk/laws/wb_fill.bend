import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./Wasm.bend as W
import ./Encode.bend as E

law emit:
  for +xs: List<&2, Nat>
  {Model.run(xs) == S.Good{S.Buffer{xs, E.instr(W.Fill{}, Nil{})}} : S.Value}
