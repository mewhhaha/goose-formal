import Base
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TokenWindow.bend as X

# A pending half-angle is punctuation even if the cached kind is IDENT.
def check(kind: Nat, half: Bool, value: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},
    S.choose(S.bit(half),S.word(40n),S.word(kind)),S.word(1n)),value)

law matches:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +id: Nat
  for +kind: Nat
  for +half: Bool
  for +text: List<&2,Nat>
  {Model.run(data,rows,id,kind,half,text) == S.predicate(check(kind,half,X.same(data,rows,id,text))) : Maybe<&2,Bool>}
