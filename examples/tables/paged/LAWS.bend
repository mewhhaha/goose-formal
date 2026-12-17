import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Paged.bend as P
import ./Requires.bend as E
import ./Semantics.bend as S

# Look up page k >> 10 and use the low ten bits within that page.
# An absent page returns -1. Only a present page needs a pool entry.
law lookup:
  for +d: List<&2,List<&2,Nat>>
  for +p: List<&2,List<&2,Nat>>
  for +k: Nat
  {Model.run(d,p,k) == P.lookup(d,p,S.bits64(k),S.Exact{}) : S.Value}

law domain:
  for +d: List<&2,List<&2,Nat>>
  for +p: List<&2,List<&2,Nat>>
  for +k: Nat
  {P.returns(Model.run(d,p,k)) == P.accepts(G.eval(E.entry(),C.inputs(d,p,k),S.Exact{})) : Bool}
