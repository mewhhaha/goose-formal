import Base
import ./Hash.bend as H
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Semantics.bend as S

def L.hash_step(h,part):
  +h = h
  +part = part
  %H.mixed(64n,L.prime(),29n,h,part) : {Model.run(h,part) == S.word(_) : S.Value}
  {==}
