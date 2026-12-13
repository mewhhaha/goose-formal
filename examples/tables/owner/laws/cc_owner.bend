import Base
import ./Owner.bend as O
import ./Model.bend as Model

# For C, only growing and grow-shrink arrays qualify.
def wasm() -> Bool:
  False{}

law array_owner:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == Some{O.answer(wasm(),xs,id)} : Maybe<&2,Bool>}
