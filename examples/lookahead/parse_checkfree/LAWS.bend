import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TokenWindow.bend as X

# A pending half-angle is punctuation even if the cached kind is IDENT.
def check(kind: Nat, half: Bool, value: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},
    S.choose(S.bit(half),S.word(40n),S.word(kind)),S.word(1n)),value)

def keyword() -> List<&2,Nat>:
  [99n,104n,101n,99n,107n,102n,114n,101n,101n]

def read(+pos: S.Value, end: Nat, kinds: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},pos,S.word(end)),S.word(0n),
    S.apply(~S.column,S.table(kinds),S.apply(~S.pair,pos,S.word(7n))))

def look(p: S.Policy,id: Nat,end: Nat,kinds: List<&2,List<&2,Nat>>) -> S.Value:
  read(S.calculate(S.Plus{},False{},p,S.word(id),S.word(1n)),end,kinds)

def either(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},x,y)

def eq(x: S.Value,n: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},x,S.word(n))

def follows(+v: S.Value) -> S.Value:
  either(either(either(either(either(eq(v,61n),eq(v,65n)),eq(v,62n)),eq(v,64n)),eq(v,68n)),eq(v,1n))

def test(left: S.Value,right: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},left,follows(right))

# Here the lookahead is bound before testing the keyword.
def ready(left: S.Value, +right: S.Value) -> S.Value:
  S.seq(right,test(left,right))

law matches:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +id: Nat
  for +end: Nat
  for +kinds: List<&2,List<&2,Nat>>
  for +kind: Nat
  for +half: Bool
  {Model.run(data,rows,id,end,kinds,kind,half) ==
   S.predicate(ready(check(kind,half,X.same(data,rows,id,keyword())),look(S.Exact{},id,end,kinds))) : Maybe<&2,Bool>}

def accepted(a: Bool,b: Bool,c: Bool,d: Bool,e: Bool,f: Bool) -> Bool:
  Bool.pick(Bool,a,True{},Bool.pick(Bool,b,True{},Bool.pick(Bool,c,True{},
    Bool.pick(Bool,d,True{},Bool.pick(Bool,e,True{},f)))))

def result(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+e: Bool,+f: Bool) ->
  {either(either(either(either(either(S.bit(a),S.bit(b)),S.bit(c)),S.bit(d)),S.bit(e)),S.bit(f)) ==
    S.bit(accepted(a,b,c,d,e,f)) : S.Value}:
  match a b c d e:
    case True{} _ _ _ _:
      {==}
    case False{} True{} _ _ _:
      {==}
    case False{} False{} True{} _ _:
      {==}
    case False{} False{} False{} True{} _:
      {==}
    case False{} False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{} False{}:
      {==}

def accepts(+n: Nat) -> Bool:
  accepted(Nat.is_eq(n,61n),Nat.is_eq(n,65n),Nat.is_eq(n,62n),Nat.is_eq(n,64n),Nat.is_eq(n,68n),Nat.is_eq(n,1n))

def follows_ok(+n: Nat) -> {follows(S.word(n)) == S.bit(accepts(n)) : S.Value}:
  result(Nat.is_eq(n,61n),Nat.is_eq(n,65n),Nat.is_eq(n,62n),Nat.is_eq(n,64n),Nat.is_eq(n,68n),Nat.is_eq(n,1n))
