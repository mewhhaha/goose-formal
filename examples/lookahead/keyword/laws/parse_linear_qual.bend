import Base
import ./Signed.bend as Z
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TokenWindow.bend as X

# A pending half-angle is punctuation even if the cached kind is IDENT.
def check(kind: Nat, half: Bool, value: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},
    S.choose(S.bit(half),S.word(40n),S.word(kind)),S.word(1n)),value)

def keyword() -> List<&2,Nat>:
  [108n,105n,110n,101n,97n,114n]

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
  S.seq(v,either(either(either(eq(v,1n),eq(v,69n)),eq(v,15n)),
    S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},v,S.word(89n)),
      S.binary(S.SignedLe{},S.Exact{},v,S.word(100n)))))

def test(left: S.Value,right: S.Value) -> S.Value:
  S.choose(S.invert(left),S.bit(False{}),follows(right))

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

def accepted(+a: Bool, +b: Bool, +c: Bool, +lo: Bool, +hi: Bool) -> Bool:
  Bool.pick(Bool,a,True{},Bool.pick(Bool,b,True{},Bool.pick(Bool,c,True{},Bool.pick(Bool,lo,hi,False{}))))

def result(+a: Bool, +b: Bool, +c: Bool, +lo: Bool, +hi: Bool) ->
  {either(either(either(S.bit(a),S.bit(b)),S.bit(c)),S.choose(S.bit(lo),S.bit(hi),S.bit(False{}))) ==
    S.bit(accepted(a,b,c,lo,hi)) : S.Value}:
  match a b c lo:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} True{} _:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def quick(+a: Bool, +b: Bool, +c: Bool, +lo: Bool, +hi: Bool) -> S.Value:
  S.choose(S.bit(a),S.bit(True{}),S.choose(S.bit(b),S.bit(True{}),
    S.choose(S.bit(c),S.bit(True{}),S.choose(S.bit(lo),S.bit(hi),S.bit(False{})))))

def fast(+a: Bool, +b: Bool, +c: Bool, +lo: Bool, +hi: Bool) ->
  {quick(a,b,c,lo,hi) == S.bit(accepted(a,b,c,lo,hi)) : S.Value}:
  match a b c lo:
    case True{} _ _ _:
      {==}
    case False{} True{} _ _:
      {==}
    case False{} False{} True{} _:
      {==}
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def accepts(+n: Nat) -> Bool:
  accepted(Nat.is_eq(n,1n),Nat.is_eq(n,69n),Nat.is_eq(n,15n),
    Cmp.is_ge(Z.compare(n,89n)),Cmp.is_le(Z.compare(n,100n)))

def follows_ok(+n: Nat) -> {follows(S.word(n)) == S.bit(accepts(n)) : S.Value}:
  result(Nat.is_eq(n,1n),Nat.is_eq(n,69n),Nat.is_eq(n,15n),
    Cmp.is_ge(Z.compare(n,89n)),Cmp.is_le(Z.compare(n,100n)))

def branch(+n: Nat) -> S.Value:
  quick(Nat.is_eq(n,1n),Nat.is_eq(n,69n),Nat.is_eq(n,15n),
    Cmp.is_ge(Z.compare(n,89n)),Cmp.is_le(Z.compare(n,100n)))

def branch_ok(+n: Nat) -> {branch(n) == follows(S.word(n)) : S.Value}:
  %Equal.sym(S.Value,follows(S.word(n)),S.bit(accepts(n)),follows_ok(n)) : {branch(n) == _ : S.Value}
  fast(Nat.is_eq(n,1n),Nat.is_eq(n,69n),Nat.is_eq(n,15n),
    Cmp.is_ge(Z.compare(n,89n)),Cmp.is_le(Z.compare(n,100n)))

def ahead_case(+hi: Cmp, +inside: Cmp, +v: Nat) ->
  {S.choose(S.bit(Cmp.is_lt(hi)),S.choose(S.bit(Cmp.is_ge(inside)),S.Fault{},
     S.choose(S.bit(Cmp.is_lt(inside)),branch(v),S.Fault{})),S.bit(False{})) ==
   follows(S.choose(S.bit(Cmp.is_ge(hi)),S.word(0n),S.within(Cmp.is_lt(inside),S.word(v)))) : S.Value}:
  match hi inside:
    case LT{} LT{}:
      branch_ok(v)
    case LT{} EQ{}:
      {==}
    case LT{} GT{}:
      {==}
    case EQ{} _:
      {==}
    case GT{} _:
      {==}
