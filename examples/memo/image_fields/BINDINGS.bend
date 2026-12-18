import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

# Concrete names in this capture and independently extracted model.
# The shared proofs check these bindings against the executed trees.

# Image query, field scan and direct array edge.
def image_owner() -> Nat:
  0n

def image_id() -> Nat:
  1n

def image_type() -> Nat:
  2n

def image_cursor() -> Nat:
  3n

def image_row() -> Nat:
  4n

def pad_index() -> Nat:
  8n

def image_index() -> Nat:
  0n

def image() -> G.Expr:
  C.tree()

def search(plan: S.Schedule, +v0: S.Value, +v1: S.Value) -> S.Value:
  M.search0(plan,v0,v1)

def begin(+v0: S.Value, +v1: S.Value, child: @+r: S.Value -> @+key: S.Value -> S.Value, scan: @+i: S.Value -> S.Value) -> S.Value:
  M.begin0(v0,v1,child,scan)
