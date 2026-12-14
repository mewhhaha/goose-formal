import Base
import ./PathBound.bend as B
import ./Chains.bend as C
import ./Model.bend as Model
import ./Refine.bend as R
import ./Semantics.bend as S

# Lifetimes.frames and LifeFrame.cycle.
def field() -> Nat:
  9n

def key() -> Nat:
  30n

def narrow() -> Bool:
  False{}

def gate() -> S.Gate:
  S.Both{S.AboveZero{},S.Both{S.Nonnegative{key(),False{}},S.Different{key(),False{}}}}

# Stop on a nonpositive ID before any read, or on the first frame
# pointing to itself or to a negative ID. Return that frame ID.
law resolves:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for ok: {C.condition(xs,key(),narrow(),gate(),i) == S.bit(True{}) : S.Value}
  C.Answer(1n+S.rows(xs),xs,key(),narrow(),gate(),Nil{},i,Model.run(xs,i))

law necessary:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for ok: R.Defined(Model.run(xs,i))
  {C.condition(xs,key(),narrow(),gate(),i) == S.bit(True{}) : S.Value}

# Re-evaluate the generated loop with any finite number of visits.
law cutoff:
  for +n: Nat
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  B.Cutoff(S.rows(xs),n,
    Model.walk(n,S.put(field(),S.table(xs),S.blank()),S.word(i),S.word(i)),Model.run(xs,i))
