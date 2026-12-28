import Base
import ./Capture.bend as C
import ./Falling.bend as F
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as M
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def item(inside: Bool,row: List<&2,Nat>) -> S.Value:
  S.as_slice(S.within(inside,S.Good{S.Row{row}}))

def guard(absent: Bool,+inside: Bool,trim: Bool,row: List<&2,Nat>) -> S.Value:
  S.choose(S.bit(absent),S.bit(True{}),
    S.choose(S.bit(inside),
      S.choose(S.bit(trim),S.right(S.Le{},S.Exact{},14n,S.length(item(inside,row))),S.bit(True{})),
      S.bit(False{})))

def choose(absent: Bool,trim: Bool,+v: S.Value) -> S.Value:
  S.choose(S.bit(absent),S.view(Nil{}),
    S.seq(v,S.choose(S.bit(trim),S.apply(~S.subview,v,S.apply(~S.pair,S.word(14n),S.length(v))),v)))

def permitted(valid: Bool,+v: S.Value,ok: T.Active(S.bit(valid))) ->
  {S.within(valid,v) == v : S.Value}:
  match valid:
    case True{}: {==}
    case False{}:
      match ok:

def tail(+xs: List<&2,Nat>,ok: T.Active(S.bit(Nat.is_le(14n,S.count(xs))))) ->
  {choose(False{},True{},S.view(xs)) == S.Good{L.answer(False{},True{},xs)} : S.Value}:
  +n = S.count(xs)
  +result : S.Value = S.Good{L.answer(False{},True{},xs)}
  %Equal.sym(Bool,Nat.is_le(n,n),True{},F.same(n)) :
    {S.within(_,S.within(Nat.is_le(14n,n),result)) == result : S.Value}
  permitted(Nat.is_le(14n,n),result,ok)

def selected(+absent: Bool,+inside: Bool,+trim: Bool,+row: List<&2,Nat>,
             ok: T.Active(guard(absent,inside,trim,row))) ->
  {choose(absent,trim,item(inside,row)) == S.Good{L.answer(absent,trim,S.view_bytes(row))} : S.Value}:
  match absent inside trim:
    case True{} _ _: {==}
    case False{} False{} _:
      match ok:
    case False{} True{} False{}: {==}
    case False{} True{} True{}: tail(S.view_bytes(row),ok)

def L.post(i,trim,rows,ok):
  +i = i
  +trim = trim
  +rows = rows
  +absent = Cmp.is_lt(Z.compare(i,0n))
  +inside = Nat.is_lt(i,S.rows(rows))
  +row = S.row_at(rows,i)
  selected(absent,inside,trim,row,T.yes(guard(absent,inside,trim,row),ok))

def Safety.total(i,trim,rows,ok):
  +i = i
  +trim = trim
  +rows = rows
  (L.result(i,trim,rows),L.post(i,trim,rows,ok))

def Safety.satisfiable():
  (0n,False{},[[0n]],{==})

def translation(+i: Nat,+trim: Bool,+rows: List<&2,List<&2,Nat>>) ->
  {M.run(i,trim,rows) == G.eval(C.tree(),C.inputs(i,trim,rows),S.Exact{}) : S.Value}:
  {==}
