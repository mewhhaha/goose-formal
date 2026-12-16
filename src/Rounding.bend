import Base
import ./Bits.bend as B

# Positive magnitudes, with a retained significand of either parity.
# Increment when the remainder is above half a unit. At exactly
# half a unit, increment only an odd retained significand.
def nearest(r: Nat, half: Nat, odd: Bool) -> Bool:
  match r half:
    case 0n 0n: odd
    case 0n 1n+_: False{}
    case 1n+_ 0n: True{}
    case 1n+x 1n+y: nearest(x,y,odd)

def sticky(tail: Nat) -> Bool:
  match tail:
    case 0n: False{}
    case 1n+_: True{}

def increment(high: Bool, tail: Nat, odd: Bool) -> Bool:
  Bool.and(high,Bool.or(sticky(tail),odd))

def remainder(high: Bool, half: Nat, tail: Nat) -> Nat:
  match high:
    case False{}: tail
    case True{}: Nat.add(half,tail)

def lower(+tail: Nat, +room: Nat, +odd: Bool) ->
  {nearest(tail,1n+Nat.add(tail,room),odd) == False{} : Bool}:
  match tail:
    case 0n: {==}
    case 1n+k: lower(k,room,odd)

def upper(+half: Nat, +tail: Nat, +odd: Bool) ->
  {nearest(Nat.add(half,tail),half,odd) == Bool.or(sticky(tail),odd) : Bool}:
  match half:
    case 0n:
      match tail:
        case 0n: {==}
        case 1n+_: {==}
    case 1n+k: upper(k,tail,odd)

# Writing half = tail + room + 1 covers exactly 0 <= tail < half.
# The guard bit selects which half contains the remainder.
def Round(+high: Bool, +tail: Nat, +room: Nat, +odd: Bool) -> Type:
  +half = Nat.add(1n,Nat.add(tail,room))
  {nearest(remainder(high,half,tail),half,odd) == increment(high,tail,odd) : Bool}

def round(+high: Bool, +tail: Nat, +room: Nat, +odd: Bool) -> Round(high,tail,room,odd):
  match high:
    case False{}: lower(tail,room,odd)
    case True{}: upper(1n+Nat.add(tail,room),tail,odd)

# Compare both significands in a common dyadic unit. Moving to a
# smaller exponent and padding with zeros preserves the magnitude.
def Exact(+gap: Nat, +scale: Nat, +x: Nat) -> Type:
  {B.shift(scale,B.shift(gap,x)) == B.shift(Nat.add(scale,gap),x) : Nat}

def exact(+gap: Nat, +scale: Nat, +x: Nat) -> Exact(gap,scale,x):
  B.shift_twice(scale,gap,x)
