import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

def program(xs: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{4n,S.Table{xs},S.EmptyRecord{}}

def sink(ys: List<&2,List<&2,Nat>>,used: Nat,serial: Bool,need: Bool) -> S.Atom:
  S.Field{0n,S.Table{ys},S.Field{1n,S.Word{used},S.Field{2n,S.Bit{serial},S.Field{3n,S.Bit{need},S.EmptyRecord{}}}}}

# F_BOUNDS_PROVEN is bit 14 of the node's flags. The other bits stay.
def proven(flags: Nat) -> Nat:
  B.value(B.union(B.digits(64n,flags),B.unit64(14n)))

def marked(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(xs,i,1n,proven(S.cell(S.row_at(xs,i),1n)))

def order(+used: Nat,ys: List<&2,List<&2,Nat>>) -> Cmp:
  Z.compare(used,S.rows(ys))

def full(+used: Nat,ys: List<&2,List<&2,Nat>>) -> Bool:
  Cmp.is_ge(order(used,ys))

# A serial pass flags the node. A worker saves the node for later, or asks
# for a serial pass once its slice is full. It never changes a node.
def outcome(serial: Bool,full: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,need: Bool,
            +node: Nat) -> S.Atom:
  match serial full:
    case True{} _: S.Pair{program(marked(xs,node)),sink(ys,used,True{},need)}
    case False{} True{}: S.Pair{program(xs),sink(ys,used,False{},True{})}
    case False{} False{}: S.Pair{program(xs),sink(S.replaced(ys,used,0n,node),S.sum(64n,used,1n),False{},need)}

def allowed(serial: Bool,node: Bool,full: Bool,slot: Bool,room: Bool) -> S.Value:
  S.choose(S.bit(serial),S.bit(node),
    S.choose(S.bit(full),S.bit(True{}),S.choose(S.bit(slot),S.bit(room),S.bit(False{}))))

def requires(serial: Bool,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+used: Nat,node: Nat) -> S.Value:
  allowed(serial,Nat.is_lt(node,S.rows(xs)),full(used,ys),Nat.is_lt(used,S.rows(ys)),S.safe(S.Plus{},63n,used,1n))

law bound_proven:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +used: Nat
  for +serial: Bool
  for +need: Bool
  for +node: Nat
  for ok: {requires(serial,xs,ys,used,S.bits64(node)) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,used,serial,need,node) ==
    S.Good{outcome(serial,full(used,ys),xs,ys,used,need,S.bits64(node))} : S.Value}
