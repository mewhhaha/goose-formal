import Base
import ./Semantics.bend as S
import ./Scalar.bend as U
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def gate(scalar: S.Value, slot: S.Value) -> S.Value:
  S.choose(S.invert(scalar),S.bit(False{}),slot)

def combine(+scalar: Bool, +slot: Bool) ->
  {gate(S.bit(scalar),S.bit(slot)) == S.bit(Bool.and(scalar,slot)) : S.Value}:
  match scalar:
    case True{}:
      {==}
    case False{}:
      {==}

def exact(+xs: List<&2,List<&2,Nat>>, +id: Nat, +p: S.Policy) ->
  {gate(U.source(xs,id,U.scalar(S.row_at(xs,id)),p),U.source(xs,id,U.slot(S.row_at(xs,id)),p)) ==
   S.bit(Laws.answer(xs,id)) : S.Value}:
  +row = S.row_at(xs,id)
  +a = U.scalar(row)
  +b = U.slot(row)
  %Equal.sym(S.Value,U.source(xs,id,a,p),S.bit(U.result(xs,id,a)),U.correct(xs,id,a,p,{==})) :
    {gate(_,U.source(xs,id,b,p)) == S.bit(Laws.answer(xs,id)) : S.Value}
  %Equal.sym(S.Value,U.source(xs,id,b,p),S.bit(U.result(xs,id,b)),U.correct(xs,id,b,p,{==})) :
    {gate(S.bit(U.result(xs,id,a)),_) == S.bit(Laws.answer(xs,id)) : S.Value}
  combine(U.result(xs,id,a),U.result(xs,id,b))

def Laws.scalar_slot(xs,id):
  +xs = xs
  +id = id
  +row = S.row_at(xs,id)
  +v = gate(U.source(xs,id,U.scalar(row),S.Exact{}),U.source(xs,id,U.slot(row),S.Exact{}))
  %Equal.sym(S.Value,v,S.bit(Laws.answer(xs,id)),exact(xs,id,S.Exact{})) :
    {S.predicate(_) == Some{Laws.answer(xs,id)} : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (Laws.answer(xs,id),Laws.scalar_slot(xs,id))
