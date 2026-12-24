import Base
import ./Capped.bend as Capped
import ./Recursion.bend as Rec

# A loop over a part of a text reads the text itself. The part has `size`
# bytes from `at`, and ends inside the text.
def Within(at: Nat, size: Nat, total: Nat) -> Data:
  Rec.Yes(Cmp.is_le(Nat.cmp(Nat.add(at,size),total)))

def whole(+e: Nat, +t: Nat, within: {True{} == Cmp.is_le(Nat.cmp(e,t)) : Bool}) -> Within(0n,Nat.sub(e,0n),t):
  match e:
    case 0n: Equal.sym(Bool,True{},Cmp.is_le(Nat.cmp(0n,t)),within)
    case 1n+i: Equal.sym(Bool,True{},Cmp.is_le(Nat.cmp(1n+i,t)),within)

# The checks of a slice with this start and end give that fact.
def part(at: Nat, end: Nat, +size: Nat, total: Nat, same: {size == Nat.sub(end,at) : Nat},
         order: {True{} == Cmp.is_le(Nat.cmp(at,end)) : Bool}, within: {True{} == Cmp.is_le(Nat.cmp(end,total)) : Bool}) ->
  Within(at,size,total):
  match at end total:
    case 0n +e +t:
      %Equal.sym(Nat,size,Nat.sub(e,0n),same) : Within(0n,_,t)
      whole(e,t,within)
    case 1n+a 0n +t:
      Empty.absurd(Within(1n+a,size,t),Rec.never(Equal.sym(Bool,True{},False{},order)))
    case 1n+a 1n+e 0n:
      Empty.absurd(Within(1n+a,size,0n),Rec.never(Equal.sym(Bool,True{},False{},within)))
    case 1n+a 1n+e 1n+t:
      part(a,e,size,t,same,order,within)

# So a position before the end of the part is one of the text.
def inside(at: Nat, +i: Nat, +size: Nat, total: Nat, below: {Nat.cmp(i,size) == LT{} : Cmp}, within: Within(at,size,total)) ->
  {Nat.cmp(Nat.add(at,i),total) == LT{} : Cmp}:
  match at total:
    case 0n +t:
      Capped.longer(i,size,t,below,within)
    case 1n+a 0n:
      Empty.absurd({Nat.cmp(Nat.add(1n+a,i),0n) == LT{} : Cmp},Rec.never(within))
    case 1n+a 1n+t:
      inside(a,i,size,t,below,within)
