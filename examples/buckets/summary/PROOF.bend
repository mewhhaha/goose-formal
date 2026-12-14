import Base
import ./Bucket.bend as K
import ./Mix.bend as M
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LAWS.bend as L

def L.summary(frame,base):
  %M.key_value(64n,K.first(),29n,frame,base) : {Model.run(frame,base) == _ : S.Value}
  {==}
