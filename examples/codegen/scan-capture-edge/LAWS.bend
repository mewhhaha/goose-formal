import Base
import ./RowPush.bend as R
import ./ScanEdge.bend as E
import ./ScanPatch.bend as P
import ./Semantics.bend as S
import ./Model.bend as Model

# A worker packs the target into a patch with tag 12. The main thread
# appends the current function, the target and a cursor of minus one.
def tail(worker: Bool, node: Nat) -> S.Atom:
  S.Field{15n,S.Bit{worker},S.Field{27n,S.Word{node},S.EmptyRecord{}}}

def item(node: Nat,target: Nat) -> S.Value:
  R.cons(S.word(node),R.cons(S.word(target),R.cons(S.boundary(False{},64n),R.empty())))

def row(node: Nat,target: Nat) -> List<&2,S.Cell>:
  [S.Scalar{node},S.Scalar{target},S.Ones{64n}]

def requires(worker: Bool,patch: S.Value) -> S.Value:
  S.choose(S.bit(worker),patch,S.bit(True{}))

law scan_capture_edge:
  for +edges: List<&2,List<&2,Nat>>
  for +xs: List<&2,List<&2,Nat>>
  for +cap: Nat
  for +at: Nat
  for +b: Bool
  for +worker: Bool
  for +node: Nat
  for +target: Nat
  for ok: {requires(worker,P.requires(xs,cap,at)) == S.bit(True{}) : S.Value}
  {Model.run(edges,xs,cap,at,b,worker,node,target) ==
    S.Good{E.result(worker,True{},edges,row(node,S.bits64(target)),xs,cap,at,b,tail(worker,node),12n,S.bits64(target))} : S.Value}
