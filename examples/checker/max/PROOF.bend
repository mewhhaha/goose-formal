import Base
import ./Model.bend as Model
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Compiler.bend as T

def Laws.upper_bound(i):
  match i:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n:
      {==}
    case 10n:
      {==}
    case 11n:
      {==}
    case 12n+rest:
      {==}

def Safety.total(i):
  (Laws.expected(T.primitive(i)), Laws.upper_bound(i))

def next(+n: Nat) ->
  {S.apply(~S.endpoint, S.word(1n), S.decoded(S.Good{Laws.representation(n)})) ==
    S.word(Z.weight(n)) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n:
      {==}
    case 8n:
      {==}
    case 9n+rest:
      {==}

def Laws.successor(i):
  +i = i
  %Equal.sym(S.Value, Model.run(i), S.Good{Laws.expected(T.primitive(i))}, Laws.upper_bound(i)) :
    {S.apply(~S.endpoint, S.word(1n), S.decoded(_)) ==
      S.word(Z.weight(Laws.digits(T.primitive(i)))) : S.Value}
  next(Laws.digits(T.primitive(i)))
