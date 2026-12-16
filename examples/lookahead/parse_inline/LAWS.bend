import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TokenWindow.bend as X

# A pending half-angle is punctuation even if the cached kind is IDENT.
def check(kind: Nat, half: Bool, value: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},
    S.choose(S.bit(half),S.word(40n),S.word(kind)),S.word(1n)),value)

def keyword() -> List<&2,Nat>:
  [105n,110n,108n,105n,110n,101n]

def read(+pos: S.Value, end: Nat, kinds: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.binary(S.SignedGe{},S.Exact{},pos,S.word(end)),S.word(0n),
    S.apply(~S.column,S.table(kinds),S.apply(~S.pair,pos,S.word(7n))))

def look(p: S.Policy,id: Nat,end: Nat,kinds: List<&2,List<&2,Nat>>) -> S.Value:
  read(S.calculate(S.Plus{},False{},p,S.word(id),S.word(1n)),end,kinds)

def either(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},x,y)

def eq(x: S.Value,n: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},x,S.word(n))

def coro() -> List<&2,Nat>:
  [99n,111n,114n,111n]

def allowed(+v: S.Value, other: S.Value) -> S.Value:
  either(either(either(eq(v,61n),eq(v,65n)),eq(v,62n)),S.binary(S.And{},S.Exact{},eq(v,1n),other))

def follows(out: S.Value) -> S.Value:
  out

def test(left: S.Value,right: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},left,right)

def ready(left: S.Value, +right: S.Value, other: S.Value) -> S.Value:
  S.seq(right,test(left,allowed(right,other)))

def again(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, pos: S.Value) -> S.Value:
  match pos:
    case S.Good{S.Word{i}}:
      X.same(data,rows,i,coro())
    case _:
      S.Fault{}

def compare(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +kind: Nat, +half: Bool,
            +pos: S.Value, end: Nat, kinds: List<&2,List<&2,Nat>>) -> S.Value:
  ready(check(kind,half,X.same(data,rows,id,keyword())),read(pos,end,kinds),
    again(data,rows,pos))

law matches:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +id: Nat
  for +end: Nat
  for +kinds: List<&2,List<&2,Nat>>
  for +kind: Nat
  for +half: Bool
  {Model.run(data,rows,id,end,kinds,kind,half) ==
   S.predicate(compare(data,rows,id,kind,half,S.checked(S.safe(S.Plus{},63n,id,1n),S.sum(64n,id,1n)),end,kinds)) : Maybe<&2,Bool>}
