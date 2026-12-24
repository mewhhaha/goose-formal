import Base
import ./Semantics.bend as S
import ./Model.bend as M

# The row holds the token, the id -1 of a name that no expansion binds, no
# accessor and whether the token is the name of a type.
def hidden(+token: Nat, +type_name: Bool) -> List<&2,S.Cell>:
  [S.Scalar{token},S.Ones{64n},S.Scalar{0n},S.Scalar{Bool.pick(Nat,type_name,1n,0n)}]

# The new row follows the old ones, which stay in place.
law hide:
  for +bindings: List<&2,List<&2,Nat>>
  for +token: Nat
  for +type_name: Bool
  {M.run(bindings,token,type_name) == S.put(0n,S.table(S.extend_cells(bindings,hidden(token,type_name))),S.blank()) : S.Value}
