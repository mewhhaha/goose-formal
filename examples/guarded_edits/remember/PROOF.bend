import Base
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def copy(+ok: Bool,+a: Nat,+b: Nat,+v: Nat) -> S.Value:
  +read = S.within(ok,S.word(v))
  +next = S.update(read,S.Good{L.state(a,a)},0n)
  S.seq(read,S.seq(next,S.update(S.word(b),next,2n)))

def take(+ok: Bool,a: Nat,+b: Nat,+v: Nat) ->
  {copy(ok,a,b,v) == S.within(ok,S.Good{L.state(v,b)}) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def L.remember(xs,a,b,i,skip):
  match skip:
    case True{}: {==}
    case False{}: take(Nat.is_lt(i,S.rows(xs)),a,b,S.cell(S.row_at(xs,i),0n))

def total(+ok: Bool,+v: S.Atom,p: T.Active(S.bit(ok))) ->
  {S.within(ok,S.Good{v}) == S.Good{v} : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: match p:

def Safety.total(xs,a,b,i,skip,allowed):
  match skip:
    case True{}: (L.state(b,a),{==})
    case False{}:
      +v = L.state(S.cell(S.row_at(xs,i),0n),b)
      +ok = Nat.is_lt(i,S.rows(xs))
      (v,Equal.trans(S.Value,Model.run(xs,a,b,i,False{}),L.result(xs,a,b,i,False{}),
         S.Good{v},L.remember(xs,a,b,i,False{}),total(ok,v,T.yes(S.bit(ok),allowed))))

def Safety.satisfiable():
  ([],0n,0n,0n,True{},{==})
