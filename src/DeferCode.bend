import Base
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./Target.bend as T

# The function is one labelled block. The outer loop has a block of its
# own inside it, and the inner loop another one inside a visit.
def main() -> W.Code:
  A.block(24n,T.code())

def turn() -> W.Code:
  A.body(A.block(15n,main()))

def step() -> W.Code:
  A.body(A.block(62n,turn()))

def linked(c: W.Code, visits: Nat) -> W.Code:
  W.budgeted(c,visits,0n,[])
