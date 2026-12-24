import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

# A call site with its owner, callee, live regions and node. The last
# word links to the next call and starts at -1.
def site(owner: Nat, function: Nat, live: Nat, node: Nat) -> List<&2,S.Cell>:
  [S.Scalar{owner},S.Scalar{function},S.Scalar{live},S.Scalar{node},S.Ones{64n}]

# Only a known function records the call.
def recorded(known: Bool, +calls: List<&2,List<&2,Nat>>, owner: Nat, function: Nat, live: Nat, node: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,known,S.extend_cells(calls,site(owner,function,live,node)),calls)

law record_call:
  for +live: Nat
  for +owner: Nat
  for +calls: List<&2,List<&2,Nat>>
  for +function: Nat
  for +node: Nat
  {Model.run(live,owner,calls,function,node) ==
   S.table(recorded(Bool.not(Z.high(63n,function)),calls,owner,function,live,node)) : S.Value}
