import Base
import ./Model.bend as Model
import ./ParserBounds.bend as P
import ./Semantics.bend as S

def keyword() -> List<&2,Nat>:
  [97n,115n,115n,101n,114n,116n]

def current(kind: Nat, half: Bool) -> S.Value:
  S.choose(S.bit(half),S.word(40n),S.word(kind))

def different(value: S.Value, kind: Nat) -> S.Value:
  S.binary(S.Ne{},S.Exact{},value,S.word(kind))

# const assert is a declaration when followed by ':' or '='.
# A pending half-angle has kind '>' regardless of the cached kind.
def after(+value: S.Value) -> S.Value:
  S.seq(value,P.both(different(value,36n),different(value,13n)))

def test(current: S.Value, next: S.Value, text: S.Value, last: S.Value) -> S.Value:
  S.choose(S.binary(S.Or{},S.Exact{},
    S.binary(S.Or{},S.Exact{},different(current,69n),different(next,1n)),S.invert(text)),
    S.bit(False{}),after(last))

def expression(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +end: Nat,
            +kinds: List<&2,List<&2,Nat>>, +kind: Nat, +half: Bool) -> S.Value:
  test(current(kind,half),P.look(p,id,end,kinds,1n),P.query(p,data,rows,id,keyword()),P.look(p,id,end,kinds,2n))

law matches:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +id: Nat
  for +end: Nat
  for +kinds: List<&2,List<&2,Nat>>
  for +kind: Nat
  for +half: Bool
  {Model.run(data,rows,id,end,kinds,kind,half) ==
   S.predicate(expression(S.Exact{},data,rows,id,end,kinds,kind,half)) : Maybe<&2,Bool>}
