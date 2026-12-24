import Base
import ./CallCode.bend as K
import ./GuardScanCode.bend as G
import ./RegionCode.bend as E
import ./RelativeCode.bend as L
import ./RunMachineCode.bend as M
import ./SizeCode.bend as V
import ./StorageCode.bend as C
import ./TailCode.bend as B
import ./Target.bend as T
import ./Wasm.bend as W

# The linked searches, each with the budgets of the original tables.
def kit(+d: Nat,+n: Nat) -> B.Kit:
  B.Linked{M.whole(G.whole(V.linked(d,1n+n))),V.linked(d,1n+n),C.linked(d,n),
    E.linked(d,1n+n,K.image(d,1n+n)),L.linked(d,n)}

def linked(+d: Nat,+n: Nat) ->
  {W.layered(B.source(),[T.cc_relative_tail_struct_index()],T.queries(),d,1n+n) == B.fill(B.source(),kit(d,n),W.End{}) : W.Code}:
  {==}
