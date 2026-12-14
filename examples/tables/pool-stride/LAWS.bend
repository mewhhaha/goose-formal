import Base
import ./Bits.bend as B
import ./Lookup.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z

def skip(pool: Nat, +id: Nat, size: Nat) -> Bool:
  Bool.or(Bool.or(Cmp.is_lt(Z.compare(pool,0n)),Cmp.is_lt(Z.compare(id,0n))),
    Cmp.is_ge(Z.compare(id,size)))

def valid(skip: Bool, hit: Bool, +node: Nat, nodes: List<&2,List<&2,Nat>>) -> Bool:
  Bool.or(skip,Bool.and(hit,Bool.or(Cmp.is_lt(Z.compare(node,0n)),D.inside(nodes,node))))

# Reusable slices take precedence even when both bits are set.
def stride(slices: Bool, pool: Bool, wide: Bool) -> Nat:
  Bool.pick(Nat,slices,512n,Bool.pick(Nat,pool,Bool.pick(Nat,wide,8n,4n),0n))

def answer(skip: Bool, +node: Nat, nodes: List<&2,List<&2,Nat>>, wide: Bool) -> Nat:
  +flags = D.field(nodes,node,1n)
  Bool.pick(Nat,Bool.or(skip,Cmp.is_lt(Z.compare(node,0n))),0n,
    stride(B.test(18n,flags),B.test(17n,flags),wide))

law pool_stride:
  for +nodes: List<&2,List<&2,Nat>>
  for +symbols: List<&2,List<&2,Nat>>
  for +pool: Nat
  for +id: Nat
  for +wide: Bool
  {Model.run(nodes,symbols,pool,id,wide) ==
   S.within(valid(skip(pool,id,S.rows(symbols)),D.inside(symbols,id),D.field(symbols,id,2n),nodes),
     S.word(answer(skip(pool,id,S.rows(symbols)),D.field(symbols,id,2n),nodes,wide))) : S.Value}
