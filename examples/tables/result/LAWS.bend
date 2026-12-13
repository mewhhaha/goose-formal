import Base
import ./Semantics.bend as S
import ./Lookup.bend as D
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Model.bend as Model

# For a nonnegative function node, its 32-bit symbol number points
# to a 64-bit type ID. The element of that type is the result type.
def index(symbol: Nat) -> Nat:
  B.extend(31n,32n,symbol)

def valid(negative: Bool, exists: Bool, +symbol: Nat, +symbols: List<&2,List<&2,Nat>>,
          types: List<&2,List<&2,Nat>>) -> Bool:
  +i = index(symbol)
  Bool.or(negative,Bool.and(exists,Bool.or(Cmp.is_lt(Z.compare32(symbol,0n)),
    Bool.and(D.inside(symbols,i),D.inside(types,D.field(symbols,i,1n))))))

def answer(negative: Bool, +symbol: Nat, symbols: List<&2,List<&2,Nat>>,
           types: List<&2,List<&2,Nat>>) -> Nat:
  Bool.pick(Nat,Bool.or(negative,Cmp.is_lt(Z.compare32(symbol,0n))),
    0n,D.field(types,D.field(symbols,index(symbol),1n),1n))

# Either negative sentinel returns TYPE_VOID. Every missing row on
# an active path is an error, even if its default cell would be zero.
law result_type:
  for +nodes: List<&2,List<&2,Nat>>
  for +types: List<&2,List<&2,Nat>>
  for +symbols: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(nodes,types,symbols,id) ==
    S.within(valid(Cmp.is_lt(Z.compare(id,0n)),D.inside(nodes,id),D.field(nodes,id,11n),symbols,types),
      S.word(answer(Cmp.is_lt(Z.compare(id,0n)),D.field(nodes,id,11n),symbols,types))) : S.Value}
