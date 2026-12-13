import Base
import ./Lookup.bend as D
import ./Query.bend as Q
import ./Bits.bend as B
import ./Model.bend as Model

def wide(v: Nat) -> Nat:
  B.extend(31n,32n,v)

# Island 0 can see everything. A global key needs no cell or frame.
def valid(zero: Bool, key: Bool, global: Bool, cell: Bool, frame: Bool) -> Bool:
  Bool.or(zero,Bool.and(key,Bool.or(global,Bool.and(cell,frame))))

def answer(zero: Bool, global: Bool, island: Nat, current: Nat) -> Bool:
  Bool.or(zero,Bool.or(global,Nat.is_eq(island,current)))

law visible:
  for +cells: List<&2,List<&2,Nat>>
  for +frames: List<&2,List<&2,Nat>>
  for +keys: List<&2,List<&2,Nat>>
  for +current: Nat
  for +id: Nat
  {Model.run(cells,frames,keys,current,id) ==
    Q.needed(valid(Nat.is_eq(current,0n),D.inside(keys,id),Nat.is_ne(D.field(keys,id,5n),0n),
      D.inside(cells,id),D.inside(frames,wide(D.field(cells,id,1n)))),
      answer(Nat.is_eq(current,0n),Nat.is_ne(D.field(keys,id,5n),0n),
        D.field(frames,wide(D.field(cells,id,1n)),38n),current)) : Maybe<&2,Bool>}
