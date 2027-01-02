import Base
import ./Bits.bend as B
import ./SignedThreshold.bend as H
import ./LAWS.bend as L
import ./Safety.bend as Safety

def sign(b: Bool) ->
  {B.signed_below([b],[True{}],False{}) == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: {==}

def L.lowest(a):
  +a = a
  +x = B.odd(B.high(31n,a))
  %Equal.sym(Bool,B.signed_below(B.digits(32n,a),B.zeros(31n,[True{}]),False{}),
    B.signed_below([x],[True{}],False{}),H.skip_zeroes(31n,0n,a)) :
    {Some{Bool.not(_)} == Some{True{}} : Maybe<&2,Bool>}
  %Equal.sym(Bool,B.signed_below([x],[True{}],False{}),False{},sign(x)) :
    {Some{Bool.not(_)} == Some{True{}} : Maybe<&2,Bool>}
  {==}

def Safety.total(a):
  (True{},L.lowest(a))
