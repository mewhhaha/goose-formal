import Base
import ./Bits.bend as B
import ./CompactUnsigned.bend as U
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Signed.bend as Z

# The pattern has a bit at zero and one above the next k zeroes.
def pattern(k: Nat) -> List<&2,Bool>:
  True{} <> B.zeros(k,True{} <> B.zeros(16n,Nil{}))

def pair(+k: Nat) ->
  {B.value(pattern(k)) == 1n+Z.weight(1n+k) : Nat}:
  %U.singleton(k,16n) :
    {1n+Z.twice(B.value(B.zeros(k,True{} <> B.zeros(16n,Nil{})))) == 1n+Z.twice(_) : Nat}
  {==}

def L.value(a,k,lower):
  +a = a
  +k = k
  %lower :
    {Some{B.matches(pattern(_),a)} ==
     Some{Nat.is_eq(a,1n+Z.weight(1n+k))} : Maybe<&2,Bool>}
  +bits = pattern(k)
  %pair(k) : {Some{B.matches(bits,a)} == Some{Nat.is_eq(a,_)} : Maybe<&2,Bool>}
  %B.matches_value(bits,a) : {Some{B.matches(bits,a)} == Some{_} : Maybe<&2,Bool>}
  {==}

def Safety.total(a):
  +a = a
  (B.matches(pattern(14n),a),{==})
