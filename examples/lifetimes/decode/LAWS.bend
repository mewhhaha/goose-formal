import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FormalEntry.bend as E
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SymbolThreshold.bend as H

law decode:
  for +xs: List<&2,List<&2,Nat>>
  for +s: Nat
  for +f: Nat
  for +e: Nat
  for allowed: {G.eval(Q.entry(),C.inputs(xs,s,f,e),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,s,f,e) == S.word(E.expected(xs,s,f,e,B.value(B.expand(H.groups(),64n)))) : S.Value}
