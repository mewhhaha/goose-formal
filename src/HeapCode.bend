import Base
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./Target.bend as T

# The function is one labelled block between its entry and its return.
def main() -> W.Code:
  A.block(2n,T.nest_body())

# The function from one of its statements on. The three operands start at
# instructions 44, 45 and 46, and the walk at 47.
def from(+k: Nat, +child: W.Code, +links: Nat) -> W.Code:
  W.relink_as(A.after(k,main()),T.nest_index(),4n,child,links)

# What an operand does with the answer of its call.
def judge(+k: Nat) -> W.Code:
  A.after(30n,A.block(k,main()))

# The sibling walk. Its last instruction is the only backedge.
def turn() -> W.Code:
  A.body(A.block(58n,main()))

def linked(child: W.Code) -> W.Code:
  W.relink_as(turn(),T.nest_index(),4n,child,0n)

def step(child: W.Code, next: W.Code) -> W.Code:
  W.rewind(linked(child),next)

# The rest of a visit after its call.
def call_rest() -> W.Code:
  A.after(8n,A.block(4n,turn()))

def move(child: W.Code, next: W.Code) -> W.Code:
  A.after(5n,step(child,next))

def tail() -> W.Code:
  A.after(59n,main())

def exit() -> W.Code:
  A.after(3n,T.nest_body())
