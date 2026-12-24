import Base
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety

# Each choice appends one literal.
def chosen(+zero: Bool, +one: Bool, +xs: List<&2,Nat>) ->
  {S.choose(S.bit(zero),S.Good{S.Buffer{xs,L.flag(48n)}},
     S.choose(S.bit(one),S.Good{S.Buffer{xs,L.flag(49n)}},S.Good{S.Buffer{xs,L.flag(50n)}})) ==
   S.Good{S.Buffer{xs,L.flag(Bool.pick(Nat,zero,48n,Bool.pick(Nat,one,49n,50n)))}} : S.Value}:
  match zero one:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def L.emit(xs,opt):
  +opt = opt
  chosen(Nat.is_eq(opt,0n),Nat.is_eq(opt,1n),xs)

def Safety.total(xs,opt):
  +xs = xs
  +opt = opt
  (S.Buffer{xs,L.flag(L.level(opt))},L.emit(xs,opt))
