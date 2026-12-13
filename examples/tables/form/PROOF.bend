import Base
import ./Semantics.bend as S
import ./Scalar.bend as U
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def select(relative: S.Value, stored: S.Value, p: S.Policy) -> S.Value:
  S.choose(S.binary(S.Or{},p,relative,stored),S.word(1n),S.word(0n))

def combine(+relative: Bool, +stored: Bool, p: S.Policy) ->
  {select(S.bit(relative),S.bit(stored),p) == S.word(Laws.form(relative,stored)) : S.Value}:
  match relative stored:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def exact(+xs: List<&2,List<&2,Nat>>, +id: Nat, +p: S.Policy) ->
  {select(U.source(xs,id,U.relative(S.row_at(xs,id)),p),U.source(xs,id,U.encoded(S.row_at(xs,id)),p),p) ==
   S.word(Laws.answer(xs,id)) : S.Value}:
  +row = S.row_at(xs,id)
  +a = U.relative(row)
  +b = U.encoded(row)
  %Equal.sym(S.Value,U.source(xs,id,a,p),S.bit(U.result(xs,id,a)),U.correct(xs,id,a,p,{==})) :
    {select(_,U.source(xs,id,b,p),p) == S.word(Laws.answer(xs,id)) : S.Value}
  %Equal.sym(S.Value,U.source(xs,id,b,p),S.bit(U.result(xs,id,b)),U.correct(xs,id,b,p,{==})) :
    {select(S.bit(U.result(xs,id,a)),_,p) == S.word(Laws.answer(xs,id)) : S.Value}
  combine(U.result(xs,id,a),U.result(xs,id,b),p)

def Laws.value_form(xs,id):
  exact(xs,id,S.Exact{})

def Safety.total(xs,id):
  +xs = xs
  +id = id
  (S.Word{Laws.answer(xs,id)},Laws.value_form(xs,id))
