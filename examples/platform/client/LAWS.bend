import Base
import ./Model.bend as Model
import ./Semantics.bend as S

law no_client:
  for mode: Nat
  for socket: Nat
  for argv: Nat
  {Model.run(mode, socket, argv) == S.boundary(True{}, 0n) : S.Value}
