import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def test(+negative: Bool, +stored: Nat, +node: Nat) ->
  {S.predicate(S.choose(S.bit(Cmp.is_ge(Z.order(negative, False{}, node, 0n))),
    S.bit(Nat.is_eq(stored, node)), S.bit(False{}))) ==
    Some{Bool.and(Bool.not(negative), Nat.is_eq(stored, node))} : Maybe<&2, Bool>}:
  match negative node:
    case True{} _:
      {==}
    case False{} 0n:
      {==}
    case False{} 1n+n:
      {==}

def Laws.raw_node(stored, node):
  +node = node
  test(Z.high(63n, node), stored, node)

def Safety.total(stored, node):
  (Laws.matches(stored, node), Laws.raw_node(stored, node))
