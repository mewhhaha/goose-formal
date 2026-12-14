import Base
import ./ArraySymbol.bend as A
import ./LAWS.bend as L
import ./Lookup.bend as U
import ./Model.bend as Model
import ./Safety.bend as Safety

def L.local_array(types,symbols,facts,i):
  A.result(types,symbols,facts,i)

def Safety.total(types,symbols,facts,i,allowed):
  +types = types
  +symbols = symbols
  +facts = facts
  +i = i
  +answer = A.answer(types,symbols,facts,i)
  (answer,U.predicate(Model.run(types,symbols,facts,i),A.domain(types,symbols,facts,i),answer,
    A.entry(types,symbols,facts,i),L.local_array(types,symbols,facts,i),
    A.domain_test(types,symbols,facts,i),allowed))

def Safety.satisfiable():
  ([[5n]],([[]],([[]],(0n,{==}))))
