import Base
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./Target.bend as T

# The function is one labelled block between its entry and its return.
def main() -> W.Code:
  A.block(2n,T.nest_body())

# The sibling walk. Its last instruction is the only backedge.
def turn() -> W.Code:
  A.body(A.block(45n,main()))

# Every branch of the visit but the backedge leaves the walk.
def linked(child: W.Code) -> W.Code:
  W.relink_as(turn(),T.nest_index(),4n,child,0n)

def step(child: W.Code, next: W.Code) -> W.Code:
  W.rewind(linked(child),next)

# The rest of a visit after its sibling test.
def call_rest() -> W.Code:
  A.after(8n,A.block(5n,turn()))

def move(child: W.Code, next: W.Code) -> W.Code:
  A.after(6n,step(child,next))

def tail(child: W.Code) -> W.Code:
  W.relink_as(A.after(46n,main()),T.nest_index(),4n,child,0n)

def exit() -> W.Code:
  A.after(3n,T.nest_body())
