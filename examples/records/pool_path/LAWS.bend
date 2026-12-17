import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

# The only visible output is the path in OptBoundState. A negative
# owner denotes a standalone symbol. It has no component field.
def path(symbol: Nat, field: S.Atom) -> S.Atom:
  S.Field{36n,S.Word{symbol},S.Field{37n,field,S.Field{38n,S.Bit{False{}},S.EmptyRecord{}}}}

def result(negative: Bool, i: Nat, owner: Nat, component: Nat) -> S.Atom:
  Bool.pick(S.Atom,negative,path(i,S.Limit{True{},0n}),path(owner,S.Word{component}))

def chosen(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Atom:
  +row = S.row_at(xs,i)
  +owner = S.cell(row,12n)
  result(Cmp.is_lt(Z.compare(owner,0n)),i,owner,S.cell(row,13n))

law resolve:
  for +xs: List<&2,List<&2,Nat>>
  for prior: Nat
  for field: Nat
  for imm: Bool
  for +symbol: Nat
  {Model.run(xs,prior,field,imm,symbol) ==
    S.within(Nat.is_lt(symbol,S.rows(xs)),S.Good{chosen(xs,symbol)}) : S.Value}
