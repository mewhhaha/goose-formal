import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./StorageTypeText.bend as T

# An invalid ID or a non-relative type uses g_t followed by the signed ID.
# A relative cell uses GVarRelative for size zero or uint<size * 8>_t.
law emit:
  for +xs: List<&2,List<&2,Nat>>
  for +pre: List<&2,Nat>
  for +id: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,pre,id),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,pre,id) == T.text(xs,pre,id) : S.Value}
