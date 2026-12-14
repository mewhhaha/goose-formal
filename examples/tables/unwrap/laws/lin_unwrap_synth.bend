import Base
import ./PathBound.bend as B
import ./Chains.bend as C
import ./Model.bend as Model
import ./Refine.bend as R
import ./Semantics.bend as S

# Program.nodes and the signed i32 Node.left column.
def field() -> Nat:
  4n

def key() -> Nat:
  7n

def narrow() -> Bool:
  True{}

def test() -> S.Gate:
  S.BitSet{1n,34n}

def gate() -> S.Gate:
  S.Both{S.TagIs{2n,True{},18n},test()}

# Follow synthetic unary nodes (flag bit 34) through Node.left.
# Return the first other node or a sign-extended negative sentinel.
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
