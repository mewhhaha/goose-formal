import Base
import ./Semantics.bend as S
import ./Signed.bend as Z

def separator(+a: Nat) -> Bool:
  Bool.or(Nat.is_eq(a, 47n), Nat.is_eq(a, 92n))

def long(tail: List<&2, Nat>) -> Bool:
  Cmp.is_gt(Z.compare(3n+S.count(tail), 2n))

def absolute(data: List<&2, Nat>) -> Bool:
  match data:
    case Nil{}:
      False{}
    case a <> Nil{}:
      separator(a)
    case a <> b <> Nil{}:
      separator(a)
    case a <> b <> c <> t:
      Bool.or(separator(a), Bool.and(long(t), Nat.is_eq(b, 58n)))

def condition(slash: Bool, back: Bool, test: Bool, colon: Bool) -> S.Value:
  S.choose(S.choose(S.bit(slash), S.bit(True{}), S.bit(back)), S.bit(True{}),
    S.choose(S.bit(test), S.bit(colon), S.bit(False{})))

def decisions(+slash: Bool, +back: Bool, +test: Bool, +colon: Bool) ->
  {condition(slash, back, test, colon) ==
    S.bit(Bool.or(Bool.or(slash, back), Bool.and(test, colon))) : S.Value}:
  match slash back test:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def right_false(+x: Bool) -> {Bool.or(x, False{}) == x : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def short(+a: Nat) ->
  {condition(Nat.is_eq(a, 47n), Nat.is_eq(a, 92n), False{}, False{}) == S.bit(separator(a)) : S.Value}:
  +p = Nat.is_eq(a, 47n)
  +q = Nat.is_eq(a, 92n)
  %right_false(Bool.or(p, q)) :
    {condition(p, q, False{}, False{}) == S.bit(_) : S.Value}
  decisions(p, q, False{}, False{})

def guards(+slash: Bool, +back: Bool, +next: S.Value) ->
  {S.choose(S.bit(slash), S.bit(True{}), S.choose(S.bit(Bool.not(back)), next, S.bit(True{}))) ==
   S.choose(S.choose(S.bit(slash), S.bit(True{}), S.bit(back)), S.bit(True{}), next) : S.Value}:
  match slash back:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# On lengths representable as nonnegative i64s, the colon check depends
# only on the first two bytes and the existence of a third one.
def rooted(data: List<&2, Nat>) -> Bool:
  match data:
    case Nil{}:
      False{}
    case a <> Nil{}:
      separator(a)
    case a <> b <> Nil{}:
      separator(a)
    case a <> b <> c <> t:
      Bool.or(separator(a), Nat.is_eq(b, 58n))

def valid(+data: List<&2, Nat>) -> Type:
  {Z.high(63n, S.count(data)) == False{} : Bool}

def rooted_valid(+data: List<&2, Nat>, ok: valid(data)) ->
  {absolute(data) == rooted(data) : Bool}:
  match data:
    case Nil{}:
      {==}
    case a <> Nil{}:
      {==}
    case a <> b <> Nil{}:
      {==}
    case +a <> +b <> c <> +t:
      %Equal.sym(Bool, Z.high(63n, 3n+S.count(t)), False{}, ok) :
        {Bool.or(separator(a), Bool.and(Cmp.is_gt(Z.order(_, False{}, 3n+S.count(t), 2n)), Nat.is_eq(b, 58n))) ==
          Bool.or(separator(a), Nat.is_eq(b, 58n)) : Bool}
      {==}

# Either an explicit current/parent directory or a prefix followed by
# one of the two separators. Hidden filenames alone do not qualify.
def relative(data: List<&2, Nat>) -> Bool:
  match data:
    case Nil{}:
      False{}
    case a <> Nil{}:
      Nat.is_eq(a, 46n)
    case a <> +b <> Nil{}:
      Bool.and(Nat.is_eq(a, 46n), Bool.or(separator(b), Nat.is_eq(b, 46n)))
    case a <> +b <> c <> t:
      Bool.and(Nat.is_eq(a, 46n),
        Bool.or(separator(b), Bool.and(Nat.is_eq(b, 46n), separator(c))))

def spelling(+data: List<&2, Nat>) -> Bool:
  Bool.or(absolute(data), relative(data))

def spelled(+data: List<&2, Nat>) -> Bool:
  Bool.or(rooted(data), relative(data))

def bit(v: S.Value, b: Bool, p: {v == S.bit(b) : S.Value}) ->
  {S.predicate(v) == Some{b} : Maybe<&2, Bool>}:
  %p : {S.predicate(v) == S.predicate(_) : Maybe<&2, Bool>}
  {==}

def first_bit(+b: Bool, q: S.Value, c: Bool, r: {q == S.bit(c) : S.Value}) ->
  {S.predicate(S.choose(S.bit(b), S.bit(True{}), q)) == Some{Bool.or(b, c)} : Maybe<&2, Bool>}:
  match b:
    case True{}:
      {==}
    case False{}:
      bit(q, c, r)

def first(+v: S.Value, +b: Bool, q: S.Value, c: Bool,
          p: {v == S.bit(b) : S.Value}, r: {q == S.bit(c) : S.Value}) ->
  {S.predicate(S.choose(v, S.bit(True{}), q)) == Some{Bool.or(b, c)} : Maybe<&2, Bool>}:
  %Equal.sym(S.Value, v, S.bit(b), p) :
    {S.predicate(S.choose(_, S.bit(True{}), q)) == Some{Bool.or(b, c)} : Maybe<&2, Bool>}
  first_bit(b, q, c, r)

def dot(dot: Bool, next: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(dot)), S.bit(False{}), next)

def single(+x: Bool) -> {dot(x, S.bit(True{})) == S.bit(x) : S.Value}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

def pair(+x: Bool, +s: Bool, +b: Bool, +d: Bool) ->
  {dot(x, condition(s, b, d, True{})) ==
    S.bit(Bool.and(x, Bool.or(Bool.or(s,b), d))) : S.Value}:
  match x s b d:
    case False{} _ _ _:
      {==}
    case True{} True{} _ _:
      {==}
    case True{} False{} True{} _:
      {==}
    case True{} False{} False{} True{}:
      {==}
    case True{} False{} False{} False{}:
      {==}

def triple(x: Bool, s: Bool, b: Bool, d: Bool, y: Bool, z: Bool) -> S.Value:
  dot(x, S.choose(S.choose(S.bit(s), S.bit(True{}), S.bit(b)), S.bit(True{}),
    S.choose(S.bit(d), S.choose(S.bit(y), S.bit(True{}), S.bit(z)), S.bit(False{}))))

def three(+x: Bool, +s: Bool, +b: Bool, +d: Bool, +y: Bool, +z: Bool) ->
  {triple(x,s,b,d,y,z) ==
    S.bit(Bool.and(x, Bool.or(Bool.or(s,b), Bool.and(d, Bool.or(y,z))))) : S.Value}:
  match x s b d y:
    case False{} _ _ _ _:
      {==}
    case True{} True{} _ _ _:
      {==}
    case True{} False{} True{} _ _:
      {==}
    case True{} False{} False{} False{} _:
      {==}
    case True{} False{} False{} True{} True{}:
      {==}
    case True{} False{} False{} True{} False{}:
      {==}

# Stack control flow in the two functions. The caller follows a nested
# branch rather than consuming the source-level Boolean as a single value.
def either(a: Bool, b: Bool, next: S.Value) -> S.Value:
  S.choose(S.bit(a), S.bit(True{}), S.choose(S.bit(Bool.not(b)), next, S.bit(True{})))

def drive(a: Bool, b: Bool, test: Bool, colon: Bool, +next: S.Value) -> S.Value:
  either(a, b, S.choose(S.bit(test),
    S.choose(S.bit(Bool.not(colon)), next, S.bit(True{})), next))

def jump(+a: Bool, +b: Bool, +test: Bool, +colon: Bool, x: S.Value, y: S.Value,
         e: {x == y : S.Value}) ->
  {drive(a,b,test,colon,x) == S.choose(condition(a,b,test,colon), S.bit(True{}), y) : S.Value}:
  match a b test colon:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} False{} _:
      e
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      e

def check_dot(+x: Bool, a: S.Value, b: S.Value, e: {a == b : S.Value}) ->
  {S.choose(S.bit(x), a, S.bit(False{})) == dot(x, b) : S.Value}:
  match x:
    case False{}:
      {==}
    case True{}:
      e

def suffix(+x: Bool, +a: Bool, +b: Bool, +next: S.Value) ->
  {S.choose(S.bit(x), either(a, b, next), S.bit(False{})) ==
    dot(x, S.choose(S.choose(S.bit(a), S.bit(True{}), S.bit(b)), S.bit(True{}), next)) : S.Value}:
  check_dot(x, either(a, b, next),
    S.choose(S.choose(S.bit(a), S.bit(True{}), S.bit(b)), S.bit(True{}), next), guards(a, b, next))
