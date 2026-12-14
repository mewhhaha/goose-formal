import Base
import ./PathBound.bend as B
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

def trial(n: Nat, +fs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +frame: Nat, node: Nat) -> S.Value:
  root = S.put(9n,S.table(fs),S.put(13n,S.table(xs),S.put(140n,S.word(frame),S.blank())))
  initial = S.within(Nat.is_lt(frame,S.rows(fs)),S.word(first(fs,frame)))
  S.bind(initial,+v => Model.walk(n,root,S.word(node),v))

# The number of exits determines the budget, even with more frames.
law cutoff:
  for +n: Nat
  for +fs: List<&2,List<&2,Nat>>
  for +xs: List<&2,List<&2,Nat>>
  for +frame: Nat
  for +node: Nat
  B.Cutoff(S.rows(xs),n,trial(n,fs,xs,frame,node),Model.run(fs,xs,frame,node))
