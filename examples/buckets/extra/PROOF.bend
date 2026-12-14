import Base
import ./Bucket.bend as K
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Semantics.bend as S

def L.bucket(x,mask):
  %K.unchecked(64n,32n,K.first(),x,mask) : {Model.run(x,mask) == _ : S.Value}
  {==}
