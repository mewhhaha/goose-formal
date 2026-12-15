import Base
import ./Semantics.bend as S
import ./Model.bend as Model

# The six previous effect indices become -1, all four validation
# flags are cleared, and the epoch advances by one.
def cleared(epoch: Nat) -> S.Atom:
  +none : S.Atom = S.Limit{True{},0n}
  +off : S.Atom = S.Bit{False{}}
  S.Field{17n,none,S.Field{18n,none,S.Field{19n,off,
    S.Field{22n,S.Word{S.sum(64n,epoch,1n)},
    S.Field{23n,none,S.Field{24n,none,S.Field{25n,none,S.Field{26n,none,
    S.Field{85n,off,S.Field{86n,off,S.Field{87n,off,S.EmptyRecord{}}}}}}}}}}}}

law reset:
  for first: Nat
  for last: Nat
  for validated: Bool
  for +epoch: Nat
  for barrier: Nat
  for shrink: Nat
  for store: Nat
  for kill: Nat
  for stores: Bool
  for shallow: Bool
  for shrinks: Bool
  for ok: {S.bit(S.safe(S.Plus{},63n,epoch,1n)) == S.bit(True{}) : S.Value}
  {Model.run(first,last,validated,epoch,barrier,shrink,store,kill,stores,shallow,shrinks) ==
   S.Good{cleared(epoch)} : S.Value}
