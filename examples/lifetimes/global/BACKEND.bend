import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./LAWS.bend as Laws

def control(same: Bool, good: Bool, older: Bool, refs: Bool, live: Bool, p: S.Policy) ->
  {S.choose(S.bit(Bool.not(same)),
     S.choose(S.bit(good),
       S.choose(S.bit(older), S.choose(S.bit(refs), S.bit(live), S.bit(False{})), S.bit(False{})),
       S.bit(False{})), S.bit(True{})) ==
    Laws.condition(same,good,older,refs,live,p) : S.Value}:
  match same good older refs:
    case True{} _ _ _:
      {==}
    case False{} False{} _ _:
      {==}
    case False{} True{} False{} _:
      {==}
    case False{} True{} True{} False{}:
      {==}
    case False{} True{} True{} True{}:
      {==}

def Target.execution(now, refs, live, settled, prev_refs, prev_live, dep, record, m):
  +settled = settled
  +dep = dep
  control(Nat.is_eq(dep,now), Cmp.is_ge(Z.compare(settled,0n)), Nat.is_eq(dep,settled),
    Nat.is_eq(refs,prev_refs), Nat.is_eq(live,prev_live), S.Modulo{m})
