import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Lookup.bend as D
import ./Bits.bend as B
import ./Model.bend as Model

# Negative symbols and negative node links both mean no pool.
def valid(negative: Bool, exists: Bool, +node: Nat, nodes: List<&2,List<&2,Nat>>) -> Bool:
  Bool.or(negative,Bool.and(exists,Bool.or(Cmp.is_lt(Z.compare(node,0n)),D.inside(nodes,node))))

# F_REUSABLE selects a pool. Only then can F_REUSABLE_SLICES change
# its mode from 1 to 2. Other flag bits have no effect.
def mode(reusable: Bool, slices: Bool) -> Nat:
  Bool.pick(Nat,reusable,Bool.pick(Nat,slices,2n,1n),0n)

def answer(negative: Bool, +node: Nat, nodes: List<&2,List<&2,Nat>>) -> Nat:
  +flags = D.field(nodes,node,1n)
  Bool.pick(Nat,Bool.or(negative,Cmp.is_lt(Z.compare(node,0n))),0n,
    mode(B.test(17n,flags),B.test(18n,flags)))

law pool_mode:
  for +nodes: List<&2,List<&2,Nat>>
  for +symbols: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(nodes,symbols,id) ==
    S.within(valid(Cmp.is_lt(Z.compare(id,0n)),D.inside(symbols,id),D.field(symbols,id,2n),nodes),
      S.word(answer(Cmp.is_lt(Z.compare(id,0n)),D.field(symbols,id,2n),nodes))) : S.Value}
