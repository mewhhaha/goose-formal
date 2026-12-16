import Base
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Token.bend as T
import ./Positive.bend as P
import ./Signed.bend as Z

def checked(+b: Bool, +n: Nat, ok: T.Active(S.bit(b))) ->
  {S.checked(b,n) == S.word(n) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: match ok:

def finish(xs: List<&2,List<&2,Nat>>, +idx: S.Value, ty: Nat) -> S.Value:
  S.seq(idx,S.apply(~S.pair,idx,S.table(S.extend_cells(xs,[S.Scalar{S.bits64(ty)}]))))

def L.append_local(xs,params,ty,ok):
  +xs = xs
  +params = params
  +ty = ty
  +safe = S.safe(S.Plus{},63n,params,S.rows(xs))
  +n = S.sum(64n,params,S.rows(xs))
  %Equal.sym(S.Value,S.checked(safe,n),S.word(n),checked(safe,n,T.yes(S.bit(safe),ok))) :
    {finish(xs,_,ty) == S.Good{L.inserted(xs,params,ty)} : S.Value}
  {==}

def Safety.total(xs,params,ty,ok):
  +xs = xs
  +params = params
  +ty = ty
  (L.inserted(xs,params,ty),L.append_local(xs,params,ty,ok))

def initial(+x: Nat, ok: Z.Below(Nat.add(x,0n),Z.weight(63n))) ->
  {S.bit(S.safe(S.Plus{},63n,x,0n)) == S.bit(True{}) : S.Value}:
  %P.safe(63n,x,0n,ok) : {S.bit(S.safe(S.Plus{},63n,x,0n)) == S.bit(_) : S.Value}
  {==}

def Safety.satisfiable():
  (Nil{},(1n,(0n,initial(1n,Unit{}))))
