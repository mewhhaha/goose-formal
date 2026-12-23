import Base
import ./ScanFlags.bend as F
import ./Semantics.bend as S
import ./Model.bend as Model

def rest(value: Bool) -> S.Atom:
  S.Field{19n,S.Bit{value},S.EmptyRecord{}}

# Tag zero says that the current function has a value node.
def marked(tag: Nat,value: Bool) -> Bool:
  Bool.pick(Bool,Nat.is_eq(tag,0n),True{},value)

def result(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,cap: Nat,at: Nat,b: Bool,worker: Bool,value: Bool,
           node: Nat,+tag: Nat,flag: Nat) -> S.Atom:
  F.update(worker,4n,xs,1n,node,tag,flag,ys,cap,at,b,rest(marked(tag,value)))

law node_flag:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +cap: Nat
  for +at: Nat
  for +b: Bool
  for +worker: Bool
  for +value: Bool
  for +node: Nat
  for +tag: Nat
  for +flag: Nat
  for ok: {F.requires(worker,xs,S.bits64(node),ys,cap,at) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,cap,at,b,worker,value,node,tag,flag) ==
    S.Good{result(xs,ys,cap,at,b,worker,value,S.bits64(node),S.bits64(tag),S.bits64(flag))} : S.Value}
