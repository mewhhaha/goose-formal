import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Model.bend as Model

def word_or_zero(+inside: Bool, +v: Nat) ->
  {S.Good{Bool.pick(S.Atom,inside,S.Word{v},S.Word{0n})} ==
    S.word(Bool.pick(Nat,inside,v,0n)) : S.Value}:
  match inside:
    case True{}:
      {==}
    case False{}:
      {==}

def Laws.type_kind(data, id):
  +data = data
  +id = id
  +size = S.rows(data)
  +value = S.cell(S.row_at(data,id),0n)
  +inside = Laws.eligible(Z.high(63n,id),Z.high(63n,size),Nat.is_lt(id,size))
  Equal.trans(S.Value,Model.run(data,id),
    S.Good{Bool.pick(S.Atom,inside,S.Word{value},S.Word{0n})},S.word(Laws.kind(data,id)),
    K.lookup_safe(Z.high(63n,id),Z.high(63n,size),id,size,value,S.Word{0n}),
    word_or_zero(inside,value))

def Safety.total(data, id):
  +data = data
  +id = id
  (S.Word{Laws.kind(data,id)}, Laws.type_kind(data,id))
