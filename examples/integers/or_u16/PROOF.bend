import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def same(+xs: List<&2,Bool>) ->
  {B.union(xs,xs) == xs : List<&2,Bool>}:
  match xs:
    case Nil{}: {==}
    case False{} <> +tail:
      %same(tail) : {False{} <> B.union(tail,tail) == False{} <> _ : List<&2,Bool>}
      {==}
    case True{} <> +tail:
      %same(tail) : {True{} <> B.union(tail,tail) == True{} <> _ : List<&2,Bool>}
      {==}

def L.value(a,b):
  {==}

def L.idempotent(a):
  +a = a
  +xs = B.digits(16n,a)
  %same(xs) : {S.word(B.value(B.union(xs,xs))) == S.word(B.value(_)) : S.Value}
  {==}

def Safety.total(a,b):
  (S.Word{B.value(B.union(B.digits(16n,a),B.digits(16n,b)))},{==})
