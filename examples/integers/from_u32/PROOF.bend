import Base
import ./CheckedCast.bend as K
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def same(ok: Bool, +a: Nat) ->
  {S.within(ok,S.word(a)) == S.checked(ok,a) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def L.outcome(a):
  +a = a
  same(Bool.not(Z.high(31n,a)),a)

def L.value(a,allowed):
  +a = a
  +fits = Bool.not(Z.high(31n,a))
  K.kept(fits,S.word(a),T.yes(S.bit(fits),allowed))

def Safety.total(a,allowed):
  (S.Word{a},L.value(a,allowed))

def Safety.satisfiable():
  (0n,{==})
