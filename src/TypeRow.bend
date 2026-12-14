import Base
import ./Guard.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z

# The compiler uses a signed guard, followed by unsigned array bounds
# checks. A successful guard licenses all subsequent reads of this row.
def Legal(negative: Bool, past: Bool, hit: Bool) -> Type:
  match negative past hit:
    case False{} False{} False{}:
      Empty
    case _ _ _:
      Unit

def relation(+hit: Bool, +lo: Cmp, +hi: Cmp, proof: H.Covered(hit,lo,hi)) ->
  Legal(Cmp.is_lt(lo),Cmp.is_ge(hi),hit):
  match hit lo hi:
    case True{} LT{} _:
      Unit{}
    case False{} LT{} _:
      Unit{}
    case True{} EQ{} LT{}:
      Unit{}
    case True{} GT{} LT{}:
      Unit{}
    case False{} EQ{} LT{}:
      match proof:
    case False{} GT{} LT{}:
      match proof:
    case True{} EQ{} EQ{}:
      Unit{}
    case True{} EQ{} GT{}:
      Unit{}
    case True{} GT{} EQ{}:
      Unit{}
    case True{} GT{} GT{}:
      Unit{}
    case False{} EQ{} EQ{}:
      Unit{}
    case False{} EQ{} GT{}:
      Unit{}
    case False{} GT{} EQ{}:
      Unit{}
    case False{} GT{} GT{}:
      Unit{}

def negative(id: Nat) -> Bool:
  Cmp.is_lt(Z.compare(id,0n))

def past(id: Nat, size: Nat) -> Bool:
  Cmp.is_ge(Z.compare(id,size))

def legal(+id: Nat, +size: Nat) -> Legal(negative(id),past(id,size),Nat.is_lt(id,size)):
  relation(Nat.is_lt(id,size),Z.compare(id,0n),Z.compare(id,size),H.covered(id,size))

def present(neg: Bool, past_end: Bool) -> Bool:
  Bool.not(Bool.or(neg,past_end))

def available(xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  present(negative(id),past(id,S.rows(xs)))
