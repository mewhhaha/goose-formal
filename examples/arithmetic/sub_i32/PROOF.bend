import Base
import ./CheckedCast.bend as K
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SignedMath.bend as M
import ./Token.bend as T

def L.outcome(a,b,va):
  +a = a
  +b = b
  %Equal.sym(Bool,S.test(S.Minus{},31n,S.rank(31n,a),S.rank(31n,b)),S.safe(S.Minus{},31n,a,b),
             M.correct(S.Minus{},31n,a,b,va)) :
    {Model.run(a,b) == S.checked(_,S.difference(32n,a,b)) : S.Value}
  {==}

def L.value(a,b,allowed):
  +a = a
  +b = b
  +fits = S.safe(S.Minus{},31n,a,b)
  +value = S.difference(32n,a,b)
  +result = S.checked(fits,value)
  K.defined(fits,value,T.yes(S.binary(S.Eq{},S.Exact{},result,result),allowed))

def Safety.total(a,b,allowed):
  (S.Word{S.difference(32n,a,b)},L.value(a,b,allowed))

def Safety.satisfiable():
  (0n,(0n,{==}))
