import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Lookup.bend as D
import ./Model.bend as Model

def wide(x: Nat) -> Nat:
  B.extend(31n,32n,x)

# The packed root depth is signed i16. Outside an island (island == 0)
# take the signed maximum with the i32 bound. Otherwise keep the depth.
def answer(outside: Bool, +bound: Nat, raw: Nat) -> Nat:
  +depth = B.extend(15n,16n,raw)
  greater = Cmp.is_gt(Z.compare32(bound,depth))
  wide(Bool.pick(Nat,Bool.and(outside,greater),bound,depth))

law depth:
  for +roots: List<&2,List<&2,Nat>>
  for +island: Nat
  for +root: Nat
  for +bound: Nat
  {Model.run(roots,island,root,bound) == S.within(D.inside(roots,wide(root)),
    S.word(answer(Nat.is_eq(island,0n),bound,D.field(roots,wide(root),15n)))) : S.Value}
