import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def initial(depth: Nat) -> S.Value:
  S.put(50n, S.word(depth), S.blank())

def step(+negative: Bool, +depth: Nat) ->
  {S.choose(S.bit(Cmp.is_gt(Z.order(negative, False{}, depth, 0n))),
    S.update(S.debit(S.Exact{}, negative, depth, 1n), initial(depth), 50n),
    initial(depth)) == S.Good{Laws.after(negative, depth)} : S.Value}:
  match negative depth:
    case True{} _:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n:
      {==}
    case False{} 2n+n:
      {==}

def Laws.pop(depth):
  +depth = depth
  step(Z.high(63n, depth), depth)

def Safety.total(depth):
  +depth = depth
  (Laws.after(Z.high(63n, depth), depth), Laws.pop(depth))
