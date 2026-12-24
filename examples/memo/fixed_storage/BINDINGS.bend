import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Q
import ./Semantics.bend as S

# The parts of this capture and of the extracted model that the shared
# storage proofs refer to.
def storage_get() -> G.Expr:
  C.body1()

def storage_set() -> G.Expr:
  C.body2()

def storage_gate() -> G.Expr:
  C.gate0()

def storage_step() -> G.Expr:
  C.step0()

def storage_region() -> G.Expr:
  C.region0(C.fold0())

def storage_rules() -> K.Rules:
  Q.rules()

def storage_model(plan: S.Schedule,+r: S.Value,+i: S.Value) -> S.Value:
  M.query0(plan,r,i)
