import Base
import ./PathBound.bend as B
import ./Chains.bend as C
import ./Model.bend as Model
import ./Refine.bend as R
import ./Semantics.bend as S

# Program.types, Type.element and Type.kind respectively.
def field() -> Nat:
  5n

def key() -> Nat:
  1n

def narrow() -> Bool:
  False{}

def gate() -> S.Gate:
  S.TagIs{0n,False{},7n}

# Every followed row is TY_REF. The returned ID is the first non-reference
# type or the negative sentinel at the end of the chain.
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
