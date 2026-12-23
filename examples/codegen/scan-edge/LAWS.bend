import Base
import ./Event.bend as Event
import ./Bits.bend as B
import ./ScanEdge.bend as E
import ./ScanPatch.bend as P
import ./Semantics.bend as S
import ./Model.bend as Model

# A worker packs the symbol into a patch with tag 7. The main thread
# narrows it to i32 and appends one four-byte edge.
def tail(worker: Bool) -> S.Atom:
  S.Field{15n,S.Bit{worker},S.EmptyRecord{}}

def row(symbol: Nat) -> List<&2,S.Cell>:
  [S.Scalar{B.low(32n,symbol)}]

def requires(worker: Bool,patch: S.Value,symbol: Nat) -> S.Value:
  S.choose(S.bit(worker),patch,S.bit(Event.fits(symbol)))

law scan_edge:
  for +edges: List<&2,List<&2,Nat>>
  for +xs: List<&2,List<&2,Nat>>
  for +cap: Nat
  for +at: Nat
  for +b: Bool
  for +worker: Bool
  for +symbol: Nat
  for ok: {requires(worker,P.requires(xs,cap,at),S.bits64(symbol)) == S.bit(True{}) : S.Value}
  {Model.run(edges,xs,cap,at,b,worker,symbol) ==
    S.Good{E.result(worker,False{},edges,row(S.bits64(symbol)),xs,cap,at,b,tail(worker),7n,S.bits64(symbol))} : S.Value}
