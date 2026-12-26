import Base
import ./CheckedCast.bend as K
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Product.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def L.outcome(a,b):
  +a = a
  +b = b
  %P.fits_at(31n,a,b) : {Model.run(a,b) == S.checked(_,S.multiply(32n,a,b)) : S.Value}
  {==}

def L.value(a,b,allowed):
  +a = a
  +b = b
  +fits = S.product_fits_at(31n,a,b)
  +value = S.multiply(32n,a,b)
  +result = S.checked(fits,value)
  K.defined(fits,value,T.yes(S.binary(S.Eq{},S.Exact{},result,result),allowed))

def Safety.total(a,b,allowed):
  (S.Word{S.multiply(32n,a,b)},L.value(a,b,allowed))

def Safety.satisfiable():
  (0n,(0n,{==}))
