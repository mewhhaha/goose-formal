import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Query.bend as Q
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Model.bend as Model

def select(v: S.Value, inside: Bool, stored: Nat, p: S.Policy) -> S.Value:
  S.choose(S.binary(S.Eq{},p,v,S.word(6n)),S.word(5n),S.within(inside,S.word(stored)))

def choice(+slice: Bool, +stored: Nat) ->
  {S.choose(S.bit(slice),S.word(5n),S.word(stored)) ==
    S.word(Bool.pick(Nat,slice,5n,stored)) : S.Value}:
  match slice:
    case True{}:
      {==}
    case False{}:
      {==}

def exact(+negative: Bool, +past: Bool, +inside: Bool, +kind: Nat, +stored: Nat) ->
  {select(K.lookup(negative,past,inside,kind),inside,stored,S.Exact{}) ==
    S.within(inside,S.word(Laws.value(negative,past,kind,stored))) : S.Value}:
  match negative past inside:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      choice(Nat.is_eq(kind,6n),stored)

def Laws.array_kind(xs,id):
  +xs = xs
  +id = id
  +length = S.rows(xs)
  +row = S.row_at(xs,id)
  exact(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,length)),Nat.is_lt(id,length),
    S.cell(row,0n),S.cell(row,9n))

def valid(+inside: Bool, +n: Nat, ok: {S.bit(inside) == S.bit(True{}) : S.Value}) ->
  {S.within(inside,S.word(n)) == S.word(n) : S.Value}:
  %Equal.sym(S.Value,S.bit(inside),S.bit(True{}),ok) :
    {S.within(Q.flag(_),S.word(n)) == S.word(n) : S.Value}
  {==}

def Safety.total(xs,id,ok):
  +xs = xs
  +id = id
  +inside = Nat.is_lt(id,S.rows(xs))
  +n = Laws.answer(xs,id)
  (S.Word{n},Equal.trans(S.Value,Model.run(xs,id),S.within(inside,S.word(n)),S.word(n),
    Laws.array_kind(xs,id),valid(inside,n,ok)))

def Safety.satisfiable():
  (Nil{} <> Nil{}, (0n, {==}))
