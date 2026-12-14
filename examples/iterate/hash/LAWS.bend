import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./Model.bend as Model
import ./Semantics.bend as S

law fnv1a:
  for +xs: List<&2,Nat>
  {Model.run(xs) == S.word(H.fold(xs,32n,B.value(H.prime_bits()),B.value(H.seed_bits()))) : S.Value}

law chunks:
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  {Model.run(List.append(&2,Nat,xs,ys)) == S.word(H.fold(ys,32n,B.value(H.prime_bits()),
    H.fold(xs,32n,B.value(H.prime_bits()),B.value(H.seed_bits())))) : S.Value}
