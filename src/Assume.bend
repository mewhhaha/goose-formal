import Base
import ./Semantics.bend as S

# A conditional proof can reason about a total expression that returns
# a fixed value outside its stated domain. The premise removes that
# extra branch for each admitted input.
def value(+guard: S.Value, +actual: S.Value,
  allowed: {guard == S.bit(True{}) : S.Value},
  proof: (&a:S.Atom -> {S.choose(guard,actual,S.word(0n)) == S.Good{a} : S.Value})) ->
  (&a:S.Atom -> {actual == S.Good{a} : S.Value}):
  %allowed : (&a:S.Atom -> {S.choose(_,actual,S.word(0n)) == S.Good{a} : S.Value})
  proof

def predicate(+guard: S.Value, +actual: S.Value,
  allowed: {guard == S.bit(True{}) : S.Value},
  proof: (&a:Bool -> {S.predicate(S.choose(guard,actual,S.bit(False{}))) == Some{a} : Maybe<&2,Bool>})) ->
  (&a:Bool -> {S.predicate(actual) == Some{a} : Maybe<&2,Bool>}):
  %allowed :
    (&a:Bool -> {S.predicate(S.choose(_,actual,S.bit(False{}))) == Some{a} : Maybe<&2,Bool>})
  proof

def Agree(+guard: S.Value, x: S.Value, y: S.Value) -> Type:
  {S.choose(guard,x,S.Fault{}) == S.choose(guard,y,S.Fault{}) : S.Value}

def equal(+guard: S.Value, +x: S.Value, +y: S.Value,
  allowed: {guard == S.bit(True{}) : S.Value}, proof: Agree(guard,x,y)) ->
  {x == y : S.Value}:
  %allowed : Agree(_,x,y)
  proof

def same_bit(+guard: S.Value, +x: S.Value, +y: S.Value,
  allowed: {guard == S.bit(True{}) : S.Value}, proof: Agree(guard,x,y)) ->
  {S.predicate(x) == S.predicate(y) : Maybe<&2,Bool>}:
  %equal(guard,x,y,allowed,proof) : {S.predicate(x) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

# A caller can establish its result on the tree with substituted calls.
# The separate proof of substitution transports it to the original tree.
def through(+guard: S.Value, +actual: S.Value, +summary: S.Value, +expected: S.Value,
            substitution: Agree(guard,summary,actual),
            result: Agree(guard,summary,expected)) -> Agree(guard,actual,expected):
  +a = S.choose(guard,actual,S.Fault{})
  +b = S.choose(guard,summary,S.Fault{})
  Equal.trans(S.Value,a,b,S.choose(guard,expected,S.Fault{}),
              Equal.sym(S.Value,b,a,substitution),result)

# A condition that evaluates to anything but true excludes its inputs.
def Truth(v: S.Value) -> Type:
  match v:
    case S.Good{S.Bit{True{}}}: Unit
    case _: Empty

def absurd(-T: Type, +v: S.Value, ok: {v == S.bit(True{}) : S.Value}, refuted: Truth(v) -> Empty) -> T:
  Empty.absurd(T,refuted(%Equal.sym(S.Value,v,S.bit(True{}),ok) : Truth(_) Unit{}))

# Both parts of a condition hold, whatever decides the first one.
def both_hold(t: Bool, +b: S.Value, ok: {S.binary_with(S.And{},S.Exact{},S.bit(t),b) == S.bit(True{}) : S.Value}) ->
  {S.bit(t) == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value}:
  match t:
    case True{}: ({==},ok)
    case False{}: absurd({S.bit(False{}) == S.bit(True{}) : S.Value} & {b == S.bit(True{}) : S.Value},S.bit(False{}),ok,no => no)
