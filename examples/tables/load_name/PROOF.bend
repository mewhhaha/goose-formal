import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K

def test(+xs: List<&2,List<&2,Nat>>, +i: Nat, p: S.Policy) -> S.Value:
  +n = S.rows(xs)
  +r = S.row_at(xs,i)
  +inside = Nat.is_lt(i,n)
  kind = K.lookup(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,n)),inside,S.cell(r,0n))
  K.eval(L.rule(r),kind,inside,p)

def decision(+xs: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {test(xs,i,p) == S.bit(L.select(xs,i)) : S.Value}:
  +r = S.row_at(xs,i)
  +n = S.rows(xs)
  K.classify_as(Z.high(63n,i),Z.high(63n,n),i,n,S.cell(r,0n),L.rule(r),p,{==})

def branch(+b: Bool) ->
  {S.choose(S.bit(b),S.view(L.packed()),S.view(L.normal())) == S.Good{L.result(b)} : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def L.exact_text(xs,i):
  +xs = xs
  +i = i
  %Equal.sym(S.Value,test(xs,i,S.Exact{}),S.bit(L.select(xs,i)),decision(xs,i,S.Exact{})) :
    {S.choose(_,S.view(L.packed()),S.view(L.normal())) == S.Good{L.result(L.select(xs,i))} : S.Value}
  branch(L.select(xs,i))

def Safety.total(xs,i):
  +xs = xs
  +i = i
  (L.result(L.select(xs,i)),L.exact_text(xs,i))
