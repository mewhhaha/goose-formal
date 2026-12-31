import Base
import ./Signed.bend as Z
import ./TypeLinkResult.bend as L

# Lengths small enough for a u32 table and indices that fit a signed
# 32-bit link respectively. The two rehashers use different thresholds.
def Small(x: Nat) -> Data:
  {Z.high(32n,x) == False{} : Bool}

def Few(n: Nat) -> Data:
  {Z.high(31n,n) == False{} : Bool}

def enter(x: Nat, n: Nat, yes: {Nat.is_le(x,n) == True{} : Bool}) -> {Nat.is_lt(x,1n+n) == True{} : Bool}:
  match x n:
    case 0n _: {==}
    case 1n+i 0n: L.conflict({Nat.is_lt(1n+i,1n) == True{} : Bool},yes)
    case 1n+i 1n+j: enter(i,j,yes)

def equal(n: Nat) -> {Nat.is_lt(n,n) == False{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+m: equal(m)
