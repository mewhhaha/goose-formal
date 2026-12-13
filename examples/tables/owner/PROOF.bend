import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Owner.bend as O
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def Laws.array_owner(xs,id):
  +xs = xs
  +id = id
  +n = S.rows(xs)
  +row = S.row_at(xs,id)
  +kind = S.cell(row,0n)
  +array = S.cell(row,9n)
  +count = S.cell(row,2n)
  +wasm = Laws.wasm()
  +small = O.rejected(wasm,id)
  +v = O.source(wasm,small,Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,n)),
    Nat.is_lt(id,n),kind,array,count,S.Exact{})
  %Equal.sym(S.Value,v,S.bit(O.answer(wasm,xs,id)),
    O.safe(small,Z.high(63n,id),Z.high(63n,n),id,n,wasm,kind,array,count)) :
    {S.predicate(_) == Some{O.answer(wasm,xs,id)} : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (O.answer(Laws.wasm(),xs,id),Laws.array_owner(xs,id))
