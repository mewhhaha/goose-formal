import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Model.bend as Model

def wide(x: Nat) -> Nat:
  B.extend(31n,32n,x)

# A negative component names a root. Only the chosen index must exist.
def valid(nodes: List<&2,List<&2,Nat>>, roots: List<&2,List<&2,Nat>>,
          root: Nat, +component: Nat) -> Bool:
  Bool.pick(Bool,Cmp.is_lt(Z.compare32(component,0n)),
    Nat.is_lt(wide(root),S.rows(roots)),Nat.is_lt(wide(component),S.rows(nodes)))

def answer(nodes: List<&2,List<&2,Nat>>, roots: List<&2,List<&2,Nat>>,
           root: Nat, +component: Nat) -> Nat:
  wide(Bool.pick(Nat,Cmp.is_lt(Z.compare32(component,0n)),
    S.cell(S.row_at(roots,wide(root)),3n),S.cell(S.row_at(nodes,wide(component)),10n)))

# The chosen type ID is itself a signed 32-bit value. The statement
# covers invalid indices too, so both success and failure are specified.
law alt_type:
  for +nodes: List<&2,List<&2,Nat>>
  for +roots: List<&2,List<&2,Nat>>
  for +root: Nat
  for +component: Nat
  {Model.run(nodes,roots,root,component) == S.within(valid(nodes,roots,root,component),
    S.word(answer(nodes,roots,root,component))) : S.Value}
