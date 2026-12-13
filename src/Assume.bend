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
