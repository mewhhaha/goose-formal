import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TokenWindow.bend as X

# A pending half-angle is punctuation even if the cached kind is IDENT.
def check(kind: Nat, half: Bool, value: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},
    S.choose(S.bit(half),S.word(40n),S.word(kind)),S.word(1n)),value)

def keyword() -> List<&2,Nat>:
  [99n, 111n, 114n, 111n]

def read(+pos: S.Value, end: Nat, kinds: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},pos,S.word(end)),S.word(0n),
    S.apply(~S.column,S.table(kinds),S.apply(~S.pair,pos,S.word(7n))))

def look(p: S.Policy,id: Nat,end: Nat,kinds: List<&2,List<&2,Nat>>) -> S.Value:
  read(S.calculate(S.Plus{},False{},p,S.word(id),S.word(1n)),end,kinds)

def follows(+v: S.Value) -> S.Value:
  S.binary(S.Eq{},S.Exact{},v,S.word(61n))

def test(left: S.Value,right: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},left,follows(right))

law matches:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +id: Nat
  for +end: Nat
  for +kinds: List<&2,List<&2,Nat>>
  for +kind: Nat
  for +half: Bool
  {Model.run(data,rows,id,end,kinds,kind,half) ==
   S.predicate(test(check(kind,half,X.same(data,rows,id,keyword())),look(S.Exact{},id,end,kinds))) : Maybe<&2,Bool>}

def accepts(+n: Nat) -> Bool:
  Nat.is_eq(n,61n)

def follows_ok(+n: Nat) -> {follows(S.word(n)) == S.bit(accepts(n)) : S.Value}:
  {==}

def ahead_case(+hi: Cmp, +inside: Cmp, +v: Nat) ->
  {S.choose(S.bit(Cmp.is_lt(hi)),S.choose(S.bit(Cmp.is_ge(inside)),S.Fault{},
     S.choose(S.bit(Cmp.is_lt(inside)),follows(S.word(v)),S.Fault{})),S.bit(False{})) ==
   follows(S.choose(S.bit(Cmp.is_ge(hi)),S.word(0n),S.within(Cmp.is_lt(inside),S.word(v)))) : S.Value}:
  match hi inside:
    case LT{} LT{}:
      {==}
    case LT{} EQ{}:
      {==}
    case LT{} GT{}:
      {==}
    case EQ{} _:
      {==}
    case GT{} _:
      {==}
