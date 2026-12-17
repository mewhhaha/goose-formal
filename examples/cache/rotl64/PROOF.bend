import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def combine(+a: Nat, +b: Nat) ->
  {S.word(B.word_or(64n,a,b)) == S.word(B.value(B.union(B.digits(64n,a),B.digits(64n,b)))) : S.Value}:
  %B.word_or_bits(64n,a,b) : {S.word(B.word_or(64n,a,b)) == S.word(_) : S.Value}
  {==}

def L.result(x,n):
  +x = x
  +n = n
  combine(B.low(64n,B.shift(B.low(6n,n),x)),B.high(B.low(6n,S.difference(64n,64n,n)),x))

def Safety.total(x,n):
  +x = x
  +n = n
  (S.Word{L.rotate(x,n)},L.result(x,n))
