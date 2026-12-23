import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./EffectSpec.bend as E
import ./DeferSpec.bend as Q

# Whether an open loop entry is a defer that belongs to the current
# function, or to one reached from it by leaving function values only.
law defer_body:
  for +nodes: List<&2,List<&2,Nat>>
  for +symbols: List<&2,List<&2,Nat>>
  for +stack: List<&2,List<&2,Nat>>
  for +function_node: Nat
  for +loop_count: Nat
  {M.run(nodes,symbols,stack,function_node,loop_count) == Q.result(S.Exact{},nodes,symbols,stack,function_node,loop_count) : E.Answer()}
