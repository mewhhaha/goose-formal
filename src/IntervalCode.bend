import Base
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./BINDINGS.bend as B

# The function is one labelled block between its entry and its return.
def main() -> W.Code:
  A.block(2n,B.quote())

# The loop over fewer than eight rows, inside its own block.
def short() -> W.Code:
  A.block(71n,main())

def turn() -> W.Code:
  A.body(A.block(8n,short()))

# The halving loop.
def long() -> W.Code:
  A.block(78n,main())

def cut() -> W.Code:
  A.body(long())

# Neither loop holds another one.
def linked(c: W.Code) -> W.Code:
  W.budgeted(c,0n,0n,[])

def rest(n: Nat, k: Nat, c: W.Code) -> W.Code:
  W.budgeted(A.after(k,c),n,0n,[])
