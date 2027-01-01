import Base
import ./Model.bend as M
import ./SquareArithmetic.bend as R
import ./SquareWidth.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z

# The search clamps to [0,1025]. This states both adjacent-square
# inequalities, with an exception only at the respective endpoint.
def fits(x: Nat,u: Nat) -> Bool:
  Cmp.is_lt(Z.compare(R.square(x),u))

def Lower(+x: Nat,+u: Nat) -> Data:
  {Bool.or(Nat.is_eq(x,0n),fits(x,u)) == True{} : Bool}

def Upper(+x: Nat,+u: Nat) -> Data:
  {Bool.or(Nat.is_eq(x,1025n),Bool.not(fits(1n+x,u))) == True{} : Bool}

def Answer(+u: Nat,+v: S.Value) -> Type:
  &x:Nat -> {v == S.word(x) : S.Value} & W.Limit(x) & Lower(x,u) & Upper(x,u)

law rounded:
  for +ub: Nat
  Answer(S.bits64(ub),M.run(ub))
