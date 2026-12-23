import Base
import ./LAWS.bend as L
import ./ListLinks.bend as N
import ./ScanFlags.bend as F
import ./Token.bend as T
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S

# The source with its table access left open.
def body(set: S.Value,xs: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  S.chain(S.update(set,S.Good{S.Field{0n,S.Table{xs},S.EmptyRecord{}}},0n),+v =>
    S.apply(~S.pair,S.Good{S.Field{0n,S.Word{i},S.EmptyRecord{}}},v))

def cases(+inside: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {body(S.within(inside,S.table(ys)),xs,i) == S.within(inside,S.Good{L.result(i,ys)}) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def source(+xs: List<&2,List<&2,Nat>>,+i: Nat) ->
  {body(S.set_row(xs,i,0n,255n),xs,i) ==
    S.within(Nat.is_lt(i,S.rows(xs)),S.Good{L.result(i,S.replaced(xs,i,0n,255n))}) : S.Value}:
  +inside = Nat.is_lt(i,S.rows(xs))
  +ys = S.replaced(xs,i,0n,255n)
  %Equal.sym(S.Value,S.set_row(xs,i,0n,255n),S.within(inside,S.table(ys)),N.edit(xs,i,0n,255n)) :
    {body(_,xs,i) == S.within(inside,S.Good{L.result(i,ys)}) : S.Value}
  cases(inside,xs,ys,i)

def L.fill(last,xs,i,ok):
  +out : S.Value = S.Good{L.result(i,S.replaced(xs,i,0n,255n))}
  %F.present(Nat.is_lt(i,S.rows(xs)),out,T.yes(S.bit(Nat.is_lt(i,S.rows(xs))),ok)) : {Model.run(last,xs,i) == _ : S.Value}
  source(xs,i)

def Safety.total(last,xs,i,ok):
  (L.result(i,S.replaced(xs,i,0n,255n)),L.fill(last,xs,i,ok))

def Safety.satisfiable():
  (0n,[[0n]],0n,{==})
