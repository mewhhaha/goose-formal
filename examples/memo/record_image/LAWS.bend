import Base
import ./ByteClass.bend as D
import ./FrameOwner.bend as M
import ./Model.bend as Model
import ./RecordImage.bend as X
import ./Semantics.bend as S

# X.run is the whole rule. A record that the byte-record query accepts,
# or that has no tail field, owns no storage. A cached answer is used
# as it is. Otherwise the type of the tail decides: an array by its
# kind and count, an enum by its image flag, and any other type by the
# same question one level down. Each level stores its answer, and the
# tables returned hold every word that was stored.
law follows:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +frozen: Bool
  {Model.run(xs,ys,id,frozen) == X.run(M.Plain{S.Exact{}},xs,ys,S.bits64(id),frozen) : S.Value}

# A type that is no record is refused at once. Neither table changes,
# and no entry condition is needed.
law refuses:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +id: Nat
  for +frozen: Bool
  for plain: {D.skip(ys,S.bits64(id)) == True{} : Bool}
  {Model.run(xs,ys,id,frozen) == M.no(xs,ys) : S.Value}
