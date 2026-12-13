import Base
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

def valid(+n: Nat) -> {True{} == Nat.is_eq(n,n) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      valid(i)

def source(ok: Bool, xs: List<&2,Nat>, ys: List<&2,Nat>) -> S.Value:
  +out = S.within(ok, S.Good{S.Buffer{xs,ys}})
  S.seq(out,out)

def L.emit(xs,ys):
  +xs = xs
  +ys = ys
  %valid(S.count(ys)) : {source(_,xs,ys) == S.Good{S.Buffer{xs,ys}} : S.Value}
  {==}

def Safety.total(xs,ys):
  +xs = xs
  +ys = ys
  (S.Buffer{xs,ys},L.emit(xs,ys))
