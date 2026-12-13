import Base
import ./Model.bend as Model
import ./Semantics.bend as S

law no_aot:
  for arch: Nat
  for level: Nat
  for jobs: Nat
  for cache: Nat
  for wasm: Nat
  for path: Nat
  {Model.run(arch, level, jobs, cache, wasm, path) == S.boundary(True{}, 0n) : S.Value}
