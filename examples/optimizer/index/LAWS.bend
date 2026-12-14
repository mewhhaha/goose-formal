import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Lookup.bend as U
import ./Model.bend as Model

# The symbol flags exclude globals (2) and captures (128).
# The independent optimizer table excludes addressed locals (4).
def accepted(negative: Bool, past: Bool, symbol: Nat, below: Bool, fact: Nat) -> Bool:
  local = Nat.is_eq(B.masked(64n,symbol,130n),0n)
  stable = Nat.is_eq(B.masked(32n,fact,4n),0n)
  Bool.and(Bool.not(negative),Bool.and(Bool.not(past),Bool.and(local,Bool.and(below,stable))))

def expected(+symbols: List<&2,List<&2,Nat>>, +facts: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  accepted(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(symbols))),
    U.field(symbols,i,5n),Cmp.is_lt(Z.compare(i,S.rows(facts))),U.field(facts,i,0n))

law index_safe:
  for +symbols: List<&2,List<&2,Nat>>
  for +facts: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(symbols,facts,i) == Some{expected(symbols,facts,i)} : Maybe<&2,Bool>}
