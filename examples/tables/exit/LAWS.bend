import Base
import ./Chains.bend as C
import ./Model.bend as Model
import ./Refine.bend as R
import ./Semantics.bend as S

def first(fs: List<&2,List<&2,Nat>>, frame: Nat) -> Nat:
  S.cell(S.row_at(fs,frame),36n)

def gate(node: Nat) -> S.Gate:
  S.NotEqual{0n,True{},node}

def condition(+fs: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, +frame: Nat, node: Nat) -> S.Value:
  S.within(Nat.is_lt(frame,S.rows(fs)),C.condition(xs,1n,True{},gate(node),first(fs,frame)))

# The list in C.Answer contains precisely the preceding nonmatches.
# The result is the first matching exit ID or a negative sentinel.
law lookup:
  for +fs: List<&2,List<&2,Nat>>
  for +xs: List<&2,List<&2,Nat>>
  for +frame: Nat
  for +node: Nat
  for ok: {condition(fs,xs,frame,node) == S.bit(True{}) : S.Value}
  C.Answer(1n+S.rows(xs),xs,1n,True{},gate(node),Nil{},first(fs,frame),Model.run(fs,xs,frame,node))

law necessary:
  for +fs: List<&2,List<&2,Nat>>
  for +xs: List<&2,List<&2,Nat>>
  for +frame: Nat
  for +node: Nat
  for ok: R.Defined(Model.run(fs,xs,frame,node))
  {condition(fs,xs,frame,node) == S.bit(True{}) : S.Value}
