import Base
import ./ScanRegion.bend as R
import ./Semantics.bend as S
import ./Model.bend as Model

# A worker appends the answer behind its patches, or reports that the
# table is full. Otherwise the answer goes straight into the memo.
law region:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +cap: Nat
  for +len: Nat
  for +over: Bool
  for +worker: Bool
  for +node: Nat
  for +value: Nat
  for ok: {R.requires(worker,xs,ys,cap,len,S.bits64(node),value) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,cap,len,over,worker,node,value) ==
    S.Good{R.update(worker,xs,ys,cap,len,over,S.bits64(node),value)} : S.Value}
