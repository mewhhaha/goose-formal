import Base
import ./Sequence.bend as Q
import ./Model.bend as Model

def vert() -> List<&2,Nat>:
  [118n,101n,114n,116n]

def frag() -> List<&2,Nat>:
  [102n,114n,97n,103n]

def comp() -> List<&2,Nat>:
  [99n,111n,109n,112n]

def allowed(+xs: List<&2,Nat>) -> Bool:
  Bool.or(Bool.or(Q.equal(xs,vert()),Q.equal(xs,frag())),Q.equal(xs,comp()))

law stages:
  for +xs: List<&2,Nat>
  {Model.run(xs) == Some{allowed(xs)} : Maybe<&2,Bool>}
