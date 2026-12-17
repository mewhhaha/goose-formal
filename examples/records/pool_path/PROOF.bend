import Base
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def before(x: Nat, y: Nat, b: Bool) -> S.Value:
  S.Good{S.Field{36n,S.Word{x},S.Field{37n,S.Word{y},S.Field{38n,S.Bit{b},S.EmptyRecord{}}}}}

def finish(+b: S.Value,+i: Nat,owner: S.Value,component: S.Value,x: Nat,y: Nat,f: Bool) -> S.Value:
  +first = S.update(S.choose(b,S.word(i),owner),before(x,y,f),36n)
  +second = S.update(S.choose(b,S.boundary(True{},0n),component),first,37n)
  S.seq(first,S.seq(second,S.update(S.bit(False{}),second,38n)))

def writes(+b: Bool,+i: Nat,+owner: Nat,+col: Nat,x: Nat,y: Nat,f: Bool) ->
  {finish(S.bit(b),i,S.word(owner),S.word(col),x,y,f) ==
    S.Good{L.result(b,i,owner,col)} : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def effect(+ok: Bool,+i: Nat,+owner: Nat,+col: Nat,x: Nat,y: Nat,f: Bool) -> S.Value:
  +v = S.within(ok,S.word(owner))
  +test = S.binary(S.SignedLt{},S.Exact{},v,S.word(0n))
  S.seq(v,finish(test,i,v,S.within(ok,S.word(col)),x,y,f))

def resolve(+ok: Bool,+i: Nat,+owner: Nat,+col: Nat,x: Nat,y: Nat,f: Bool) ->
  {effect(ok,i,owner,col,x,y,f) ==
    S.within(ok,S.Good{L.result(Cmp.is_lt(Z.compare(owner,0n)),i,owner,col)}) : S.Value}:
  match ok:
    case True{}: writes(Cmp.is_lt(Z.compare(owner,0n)),i,owner,col,x,y,f)
    case False{}: {==}

def L.resolve(xs,x,y,f,i):
  +xs = xs
  +i = i
  +row = S.row_at(xs,i)
  resolve(Nat.is_lt(i,S.rows(xs)),i,S.cell(row,12n),S.cell(row,13n),x,y,f)

def present(+ok: Bool, +v: S.Atom, proof: T.Active(S.bit(ok))) ->
  {S.within(ok,S.Good{v}) == S.Good{v} : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: match proof:

def Safety.total(xs,x,y,f,i,allowed):
  +xs = xs
  +i = i
  +v = L.chosen(xs,i)
  +ok = Nat.is_lt(i,S.rows(xs))
  (v,Equal.trans(S.Value,Model.run(xs,x,y,f,i),S.within(ok,S.Good{v}),S.Good{v},
    L.resolve(xs,x,y,f,i),present(ok,v,T.yes(S.bit(ok),allowed))))

def Safety.satisfiable():
  ([[0n]],0n,0n,False{},0n,{==})
