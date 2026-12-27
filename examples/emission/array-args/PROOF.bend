import Base
import ./ArrayArgsText.bend as T
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Query.bend as Q
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def L.emit(xs,pre,id):
  +xs = xs
  +id = id
  T.loaded(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(xs))),
    Nat.is_lt(id,S.rows(xs)),S.row_at(xs,id),pre)

def valid(+inside: Bool,+answer: S.Value,ok: {S.bit(inside) == S.bit(True{}) : S.Value}) ->
  {S.within(inside,answer) == answer : S.Value}:
  %Equal.sym(S.Value,S.bit(inside),S.bit(True{}),ok) :
    {S.within(Q.flag(_),answer) == answer : S.Value}
  {==}

def Safety.total(xs,pre,id,ok):
  +xs = xs
  +pre = pre
  +id = id
  +answer : S.Atom = S.Buffer{pre,T.suffix(xs,id)}
  (answer,Equal.trans(S.Value,Model.run(xs,pre,id),T.text(xs,pre,id),S.Good{answer},
    L.emit(xs,pre,id),valid(Nat.is_lt(id,S.rows(xs)),S.Good{answer},ok)))

def Safety.satisfiable():
  ([[6n,0n,3n,0n,0n,0n,0n,0n,0n,2n,0n,1n]],([],(0n,{==})))

# Both helpers read the same row as the caller. An invalid index
# faults at the initial copy, before either guarded call can run.
def guarded(+negative: Bool,+past: Bool,+inside: Bool,+row: List<&2,Nat>,pre: List<&2,Nat>) -> S.Value:
  +v = S.within(inside,S.Good{S.Row{row}})
  kind = T.read_kind(negative,past,inside,S.cell(row,0n),S.cell(row,9n))
  S.bind(v,+copy => T.format(pre,S.choose(S.bit(inside),kind,S.Fault{}),
    S.member(copy,2n),S.choose(S.bit(inside),T.read_prefix(v),S.Fault{})))

def calls(+negative: Bool,+past: Bool,+inside: Bool,+row: List<&2,Nat>,+pre: List<&2,Nat>) ->
  {guarded(negative,past,inside,row,pre) == T.raw(negative,past,inside,row,pre) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def Safety.calls(xs,pre,id,allowed):
  +xs = xs
  +id = id
  calls(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(xs))),
    Nat.is_lt(id,S.rows(xs)),S.row_at(xs,id),pre)
