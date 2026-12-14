import Base
import ./ArraySymbol.bend as A
import ./Model.bend as Model
import ./Query.bend as Q
import ./Signed.bend as Z

# An impure argument list requires a negative field number and a
# matching local array. Only this last path reads the tables.
def required(pure: Bool, negative: Bool, domain: Bool) -> Bool:
  Bool.or(pure,Bool.or(Bool.not(negative),domain))

def stable(pure: Bool, negative: Bool, array: Bool) -> Bool:
  Bool.or(pure,Bool.and(negative,array))

def negative(field: Nat) -> Bool:
  Cmp.is_lt(Z.compare(field,0n))

law receiver:
  for +types: List<&2,List<&2,Nat>>
  for +symbols: List<&2,List<&2,Nat>>
  for +facts: List<&2,List<&2,Nat>>
  for +i: Nat
  for +field: Nat
  for +pure: Bool
  {Model.run(types,symbols,facts,i,field,pure) ==
   Q.needed(required(pure,negative(field),A.domain(types,symbols,facts,i)),
            stable(pure,negative(field),A.answer(types,symbols,facts,i))) : Maybe<&2,Bool>}
