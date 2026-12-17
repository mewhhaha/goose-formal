import Base
import ./Chains.bend as C
import ./Model.bend as Model
import ./PathBound.bend as D
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z

# Follow only N_MEMBER, N_INDEX, N_SLICE and N_UNARY. A name stops
# immediately. The selected left link of a terminal row is irrelevant.
def gate() -> S.Gate:
  S.Both{S.NotEqual{2n,True{},17n},
    S.Either{S.Either{S.Either{S.TagIs{2n,True{},21n},S.TagIs{2n,True{},22n}},
      S.TagIs{2n,True{},23n}},S.TagIs{2n,True{},18n}}}

def result(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Atom:
  +row = S.row_at(xs,i)
  Bool.pick(S.Atom,Cmp.is_lt(Z.compare(i,0n)),S.Limit{True{},1n},
    Bool.pick(S.Atom,Nat.is_eq(S.link(True{},S.cell(row,2n)),17n),
      S.Word{S.link(True{},S.cell(row,11n))},S.Limit{True{},1n}))

# The endpoint is a sentinel or the first node with a different tag.
# Only a name returns the sign-extended symbol. All other exits give -2.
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
