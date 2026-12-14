import Base
import ./ArraySymbol.bend as A
import ./Query.bend as Q
import ./Model.bend as Model

# Defined exactly when all reached lookups are valid. A match needs
# an unaliased local and a nonnegative ID naming an array type.
law local_array:
  for +types: List<&2,List<&2,Nat>>
  for +symbols: List<&2,List<&2,Nat>>
  for +facts: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(types,symbols,facts,i) ==
   Q.needed(A.domain(types,symbols,facts,i),A.answer(types,symbols,facts,i)) : Maybe<&2,Bool>}
