import Base
import ./ScanPatch.bend as P
import ./Semantics.bend as S
import ./Model.bend as Model

law patch:
  for +xs: List<&2,List<&2,Nat>>
  for +cap: Nat
  for +at: Nat
  for +b: Bool
  for +tag: Nat
  for +index: Nat
  for allowed: {P.requires(xs,cap,at) == S.bit(True{}) : S.Value}
  {Model.run(xs,cap,at,b,tag,index) ==
    S.Good{P.result(xs,cap,at,b,S.EmptyRecord{},S.bits64(tag),S.bits64(index))} : S.Value}
