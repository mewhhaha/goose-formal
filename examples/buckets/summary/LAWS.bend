import Base
import ./Bucket.bend as K
import ./Mix.bend as M
import ./Model.bend as Model
import ./Semantics.bend as S

law summary:
  for +frame: Nat
  for +base: Nat
  {Model.run(frame,base) == S.word(M.key(64n,K.first(),29n,frame,base)) : S.Value}
