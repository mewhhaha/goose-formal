import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Contracts.bend as K
import ./Requires.bend as R

# The captured search and its extracted model, with the slots of the
# receiver, node, symbol, depth, row and sibling in this caller.
def tree() -> G.Expr:
  C.body1()

def search(plan: S.Schedule, v0: S.Value, v1: S.Value, v2: S.Value, v3: S.Value, v4: S.Value, v5: S.Value) -> S.Value:
  M.nested1(plan,v0,v1,v2,v3,v4,v5)

def v0() -> Nat:
  5n

def v1() -> Nat:
  6n

def v2() -> Nat:
  7n

def v3() -> Nat:
  8n

def v4() -> Nat:
  9n

def v5() -> Nat:
  10n

# The search with the condition of its nested calls checked.
def guarded() -> G.Expr:
  K.enforce(C.body1(),R.rules())
