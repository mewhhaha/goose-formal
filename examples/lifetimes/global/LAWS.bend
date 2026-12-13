import Base
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./Model.bend as Model

# The current epoch always matches. Reusing an earlier settled epoch
# additionally requires nonnegativity and both snapshots to match.
def accept(same: Bool, valid: Bool, older: Bool, refs: Bool, live: Bool) -> Bool:
  Bool.or(same, Bool.and(valid, Bool.and(older, Bool.and(refs, live))))

def expected(now: Nat, refs: Nat, live: Nat, +settled: Nat, prev_refs: Nat, prev_live: Nat, +dep: Nat) -> Bool:
  accept(Nat.is_eq(dep,now), Bool.not(Z.high(63n,settled)), Nat.is_eq(dep,settled),
    Nat.is_eq(refs,prev_refs), Nat.is_eq(live,prev_live))

law global_epoch:
  for now: Nat
  for refs: Nat
  for live: Nat
  for settled: Nat
  for prev_refs: Nat
  for prev_live: Nat
  for dep: Nat
  {Model.run(now,refs,live,settled,prev_refs,prev_live,dep) ==
   Some{expected(now,refs,live,settled,prev_refs,prev_live,dep)} : Maybe<&2, Bool>}

def condition(same: Bool, valid: Bool, older: Bool, refs: Bool, live: Bool, +p: S.Policy) -> S.Value:
  S.choose(S.bit(same), S.bit(True{}),
    S.binary(S.And{}, p, S.binary(S.And{}, p,
      S.choose(S.bit(valid), S.bit(older), S.bit(False{})), S.bit(refs)), S.bit(live)))
