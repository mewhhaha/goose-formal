import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M

# The captured search and its extracted model, with the slots of the
# receiver, node, symbol, depth, row and sibling. A caller of the
# search uses other slots for the same proof.
def tree() -> G.Expr:
  C.tree()

def search(plan: S.Schedule, v0: S.Value, v1: S.Value, v2: S.Value, v3: S.Value, v4: S.Value, v5: S.Value) -> S.Value:
  M.nested0(plan,v0,v1,v2,v3,v4,v5)

def v0() -> Nat:
  0n

def v1() -> Nat:
  1n

def v2() -> Nat:
  2n

def v3() -> Nat:
  3n

def v4() -> Nat:
  4n

def v5() -> Nat:
  5n
