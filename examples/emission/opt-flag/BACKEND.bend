import Base
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Semantics.bend as S
import ./Target.bend as Target

# The compiled code tests for another level first and swaps the arms.
def swapped(+zero: Bool, +one: Bool, +xs: List<&2,Nat>) ->
  {S.choose(S.bit(Bool.not(zero)),
     S.choose(S.bit(Bool.not(one)),S.Good{S.Buffer{xs,L.flag(50n)}},S.Good{S.Buffer{xs,L.flag(49n)}}),
     S.Good{S.Buffer{xs,L.flag(48n)}}) ==
   S.choose(S.bit(zero),S.Good{S.Buffer{xs,L.flag(48n)}},
     S.choose(S.bit(one),S.Good{S.Buffer{xs,L.flag(49n)}},S.Good{S.Buffer{xs,L.flag(50n)}})) : S.Value}:
  match zero one:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def Target.execution(xs,opt,ptr,i0,i1,i2,m):
  +opt = opt
  swapped(Nat.is_eq(opt,0n),Nat.is_eq(opt,1n),xs)
