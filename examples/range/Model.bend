import Base
import ./Semantics.bend as S

def run(+p0: Nat, +p1: Nat, +p2: Nat) -> Maybe<Bool>:
  S.and(S.le(Some{p1}, Some{p0}), S.le(Some{p2}, S.sub(Some{p0}, Some{p1})))
