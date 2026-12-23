import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./TypeQuery.bend as K
import ./Model.bend as Model

# Arrays, structs, enums and tuples have several parts in C. The kind of a
# type is column zero of its row. An ID outside the table has no kind.
def rule() -> K.Rule:
  K.Bound{K.EitherOf{K.EitherOf{K.EitherOf{K.KindIs{5n},K.KindIs{8n}},K.KindIs{9n}},K.KindIs{13n}}}

def aggregate(+types: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +size = S.rows(types)
  K.decision(Z.high(63n,id),Z.high(63n,size),Nat.is_lt(id,size),rule(),S.cell(S.row_at(types,id),0n))

# "{}" for an aggregate and "{0}" for anything else.
def initializer(+types: List<&2,List<&2,Nat>>, +id: Nat) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,aggregate(types,id),[123n,125n],[123n,48n,125n])

law emit:
  for +types: List<&2,List<&2,Nat>>
  for +out: List<&2,Nat>
  for +id: Nat
  {Model.run(types,out,id) == S.Good{S.Buffer{out,initializer(types,id)}} : S.Value}
