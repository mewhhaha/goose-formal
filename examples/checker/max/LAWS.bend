import Base
import ./Model.bend as Model
import ./Compiler.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

# check_max returns i64. Its ceiling for u64 is the largest signed
# i64, the same answer it gives for a non-integer type.
def digits(t: T.Primitive) -> Nat:
  match t:
    case T.Signed{1n+n}:
      n
    case T.Unsigned{64n}:
      63n
    case T.Unsigned{n}:
      n
    case _:
      63n

def representation(d: Nat) -> S.Atom:
  match d:
    case 7n:
      S.Word{127n}
    case 8n:
      S.Word{255n}
    case n:
      S.Limit{False{}, n}

def expected(t: T.Primitive) -> S.Atom:
  representation(digits(t))

law upper_bound:
  for i: Nat
  {Model.run(i) == S.Good{expected(T.primitive(i))} : S.Value}

law successor:
  for +i: Nat
  {S.apply(~S.endpoint, S.word(1n), S.decoded(Model.run(i))) ==
    S.word(Z.weight(digits(T.primitive(i)))) : S.Value}
