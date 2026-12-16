import Base
import ./Semantics.bend as S

# Both scalar and record growth use the same signed guard. The number
# of missing elements decreases by one on each successful push.
def zero(k: Nat) -> Bool:
  match k:
    case 0n: True{}
    case 1n+j: False{}

def pred(k: Nat) -> Nat:
  match k:
    case 0n: 0n
    case 1n+j: j

def test(+n: Nat, +t: Nat) ->
  {zero(S.shortfall(n,t)) == Bool.not(Nat.is_lt(n,t)) : Bool}:
  match n t:
    case 0n 0n: {==}
    case 1n+i 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 1n+j: test(i,j)

def advance(+n: Nat, +t: Nat) ->
  {pred(S.shortfall(n,t)) == S.shortfall(1n+n,t) : Nat}:
  match n t:
    case 0n 0n: {==}
    case 1n+i 0n: {==}
    case 0n 1n+0n: {==}
    case 0n 1n+1n+j: {==}
    case 1n+i 1n+j: advance(i,j)

def next(+k: Nat, +n: Nat, +t: Nat, same: {k == S.shortfall(n,t) : Nat}) ->
  {pred(k) == S.shortfall(1n+n,t) : Nat}:
  %Equal.sym(Nat,k,S.shortfall(n,t),same) : {pred(_) == S.shortfall(1n+n,t) : Nat}
  advance(n,t)
