import Base
import ./Chains.bend as C
import ./Model.bend as Model
import ./PathBound.bend as D
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# Index and slice are reference-producing terminals. Member, unary
# and cast follow the signed left link. Every other terminal yields 0.
def gate() -> S.Gate:
  S.Both{S.Both{S.NotEqual{2n,True{},22n},S.NotEqual{2n,True{},23n}},
    S.Either{S.Either{S.TagIs{2n,True{},21n},S.TagIs{2n,True{},18n}},S.TagIs{2n,True{},45n}}}

def result(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Atom:
  +tag = S.link(True{},S.cell(S.row_at(xs,i),2n))
  S.Word{Bool.pick(Nat,Cmp.is_lt(Z.compare(i,0n)),0n,
    Bool.pick(Nat,Bool.or(Nat.is_eq(tag,22n),Nat.is_eq(tag,23n)),1n,0n))}

law resolves:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for ok: {C.condition(xs,7n,True{},gate(),i) == S.bit(True{}) : S.Value}
  (&ids:List<&2,Nat> -> &j:Nat ->
    C.Path(ids,xs,7n,True{},gate(),Nil{},i,j) & Z.Below(S.count(ids),1n+S.rows(xs)) &
    {Model.run(xs,i) == S.Good{result(xs,j)} : S.Value})

law necessary:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for ok: R.Defined(Model.run(xs,i))
  {C.condition(xs,7n,True{},gate(),i) == S.bit(True{}) : S.Value}

law cutoff:
  for +n: Nat
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  D.Cutoff(S.rows(xs),n,
    Model.walk(n,S.put(4n,S.table(xs),S.blank()),S.word(i),S.word(i)),Model.run(xs,i))
