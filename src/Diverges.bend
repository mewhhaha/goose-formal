import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Cursor32.bend as D

# The compiler exempts functions, function values, literals and names.
# The list is reversed to match the left-associated Boolean expression.
def skipped() -> List<&2,Nat>:
  [17n,14n,16n,15n,13n,12n,43n,3n]

def allowed(kinds: List<&2,Nat>, +tag: Nat) -> Bool:
  match kinds:
    case Nil{}: True{}
    case k <> tail: Bool.and(allowed(tail,tag),Nat.is_ne(tag,k))

def source(kinds: List<&2,Nat>, +tag: Nat) -> S.Value:
  match kinds:
    case Nil{}: S.bit(True{})
    case k <> tail:
      S.binary(S.And{},S.Exact{},source(tail,tag),S.bit(Nat.is_ne(tag,k)))

def and_value(+a: Bool, +b: Bool) ->
  {S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case False{}: {==}
    case True{}: {==}

def all(kinds: List<&2,Nat>, +tag: Nat) ->
  {source(kinds,tag) == S.bit(allowed(kinds,tag)) : S.Value}:
  match kinds:
    case Nil{}: {==}
    case +k <> +tail:
      %Equal.sym(S.Value,source(tail,tag),S.bit(allowed(tail,tag)),all(tail,tag)) :
        {S.binary(S.And{},S.Exact{},_,S.bit(Nat.is_ne(tag,k))) ==
          S.bit(Bool.and(allowed(tail,tag),Nat.is_ne(tag,k))) : S.Value}
      and_value(allowed(tail,tag),Nat.is_ne(tag,k))

def mask(flags: Nat) -> Nat:
  B.single(36n,flags)

def test(flags: Nat, k: Nat) -> Bool:
  Bool.and(Nat.is_ne(mask(flags),0n),allowed(skipped(),D.wide(k)))

def selected(+row: List<&2,Nat>) -> Bool:
  test(S.cell(row,1n),S.cell(row,2n))

def decide(+m: Nat, +k: Nat) ->
  {S.choose(S.bit(Nat.is_eq(m,0n)),S.bit(False{}),source(skipped(),k)) ==
   S.bit(Bool.and(Nat.is_ne(m,0n),allowed(skipped(),k))) : S.Value}:
  match m:
    case 0n: {==}
    case 1n+n: all(skipped(),k)

def row_case(+row: List<&2,Nat>) ->
  {S.choose(S.bit(Nat.is_eq(mask(S.cell(row,1n)),0n)),S.bit(False{}),
    source(skipped(),D.wide(S.cell(row,2n)))) == S.bit(selected(row)) : S.Value}:
  decide(mask(S.cell(row,1n)),D.wide(S.cell(row,2n)))
