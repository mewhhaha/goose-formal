import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Paged.bend as P
import ./Requires.bend as E
import ./Semantics.bend as S

# The two projected record fields must reach the callee in order,
# with the original 64-bit key and no change to either length.
law forwarding:
  for +d: List<&2,List<&2,Nat>>
  for +p: List<&2,List<&2,Nat>>
  for +k: Nat
  {Model.run(d,p,k) == Model.callee0(S.table(d),S.table(p),S.word64(k)) : S.Value}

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
