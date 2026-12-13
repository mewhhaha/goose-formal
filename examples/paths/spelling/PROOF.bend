import Base
import ./Model.bend as Model
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Paths.bend as P

def Laws.path_spelling(data):
  match data:
    case Nil{}:
      {==}
    case +a <> Nil{}:
      +x = Nat.is_eq(a, 46n)
      P.first(Model.callee0(S.view(a <> Nil{})), P.separator(a),
        P.dot(x, S.bit(True{})), x, P.short(a), P.single(x))
    case +a <> +b <> Nil{}:
      +x = Nat.is_eq(a, 46n)
      +s = Nat.is_eq(b, 47n)
      +r = Nat.is_eq(b, 92n)
      +d = Nat.is_eq(b, 46n)
      P.first(Model.callee0(S.view(a <> b <> Nil{})), P.separator(a),
        P.dot(x, P.condition(s,r,d,True{})), P.relative(a <> b <> Nil{}),
        P.short(a), P.pair(x,s,r,d))
    case +a <> +b <> +c <> +t:
      +x = Nat.is_eq(a, 46n)
      +s = Nat.is_eq(b, 47n)
      +r = Nat.is_eq(b, 92n)
      +d = Nat.is_eq(b, 46n)
      +y = Nat.is_eq(c, 47n)
      +z = Nat.is_eq(c, 92n)
      P.first(Model.callee0(S.view(a <> b <> c <> t)), P.absolute(a <> b <> c <> t),
        P.triple(x,s,r,d,y,z), P.relative(a <> b <> c <> t),
        P.decisions(Nat.is_eq(a, 47n), Nat.is_eq(a, 92n), P.long(t), Nat.is_eq(b, 58n)),
        P.three(x,s,r,d,y,z))

def Laws.syntax(data, ok):
  +data = data
  %P.rooted_valid(data, ok) :
    {Model.run(data) == Some{Bool.or(_, P.relative(data))} : Maybe<&2, Bool>}
  Laws.path_spelling(data)

def Safety.total(data):
  +data = data
  (P.spelling(data), Laws.path_spelling(data))
