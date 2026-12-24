import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Q
import ./Semantics.bend as S

# The parts of this capture and of the extracted model that the shared
# proofs of the relative field search refer to.
def relative_get() -> G.Expr:
  C.body1()

def relative_set() -> G.Expr:
  C.body3()

def relative_gate() -> G.Expr:
  C.gate0()

def relative_step() -> G.Expr:
  C.step0()

def relative_region() -> G.Expr:
  C.region0(C.fold0())

def relative_load(+r: S.Value,+i: S.Value,+k: S.Value) -> S.Value:
  M.callee0(r,i,k)

def relative_save(+r: S.Value,+i: S.Value,+k: S.Value,+b: S.Value) -> S.Value:
  M.callee1(r,i,k,b)

def relative_rules() -> K.Rules:
  Q.rules()

def relative_model(plan: S.Schedule,+r: S.Value,+i: S.Value,+own: S.Value,+t: S.Value) -> S.Value:
  M.query0(plan,r,i,own,t)
