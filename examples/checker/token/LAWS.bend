import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# Token IDs 89 through 100 denote bool, varint, then the ten fixed
# integer and float types. The varint token uses the type ID for i64.
# Zero is an internal code for absence. The emitted sentinel is -1.
def code(+token: Nat) -> Nat:
  match token:
    case 89n:
      1n
    case 90n:
      5n
    case 91n:
      2n
    case 92n:
      3n
    case 93n:
      4n
    case 94n:
      5n
    case 95n:
      6n
    case 96n:
      7n
    case 97n:
      8n
    case 98n:
      9n
    case 99n:
      10n
    case 100n:
      11n
    case _:
      0n

def result(id: Nat) -> S.Atom:
  match id:
    case 0n:
      S.Limit{True{}, 0n}
    case 1n+n:
      S.Word{1n+n}

law token_type:
  for token: Nat
  {Model.run(token) == S.Good{result(code(token))} : S.Value}
