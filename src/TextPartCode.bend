import Base
import ./Recursion.bend as Rec
import ./Semantics.bend as S
import ./Wasm.bend as W

# Compiled code checks and measures a slice in its own way, which gives the
# same answers as the source.
def over(i: Nat, j: Nat) -> {Bool.not(Cmp.is_le(Nat.cmp(i,j))) == Nat.is_gt(i,j) : Bool}:
  match i j:
    case 0n 0n: {==}
    case 0n 1n+b: {==}
    case 1n+a 0n: {==}
    case 1n+a 1n+b: over(a,b)

def greater(a: Nat, b: Nat) -> {Bool.not(Cmp.is_le(Nat.cmp(a,b))) == W.greater(a,b) : Bool}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: {==}
    case 1n+i 1n+j: over(i,j)

def minus(end: Nat, at: Nat, order: {True{} == Cmp.is_le(Nat.cmp(at,end)) : Bool}) ->
  {Nat.sub(end,at) == S.difference(64n,end,at) : Nat}:
  match end at:
    case 0n 0n: {==}
    case 0n 1n+j:
      Empty.absurd({Nat.sub(0n,1n+j) == S.difference(64n,0n,1n+j) : Nat},Rec.never(Equal.sym(Bool,True{},False{},order)))
    case 1n+i 0n: {==}
    case 1n+i 1n+j: minus(i,j,order)
