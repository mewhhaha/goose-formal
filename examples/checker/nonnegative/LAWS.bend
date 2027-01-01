import Base
import ./Capture.bend as C
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Entry
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def record(xs: Rows()) -> S.Atom:
  S.Field{33n,S.Table{xs},S.EmptyRecord{}}

def missing() -> S.Cell:
  S.NegativePower{1n}

def stored(xs: Rows(), i: Nat, v: Nat) -> S.Atom:
  record(S.replaced(xs,i,0n,v))

# An absent proof does not extend the table. At an existing position it
# clears that position like any other assignment. A real extension fills
# the intermediate rows with the same sentinel.
def final(+xs: Rows(), +i: Nat, +v: Nat) -> S.Atom:
  Bool.pick(S.Atom,Cmp.is_ge(Z.compare(i,S.rows(xs))),
    Bool.pick(S.Atom,S.negative_equal(1n,v),record(xs),stored(E.filled_rows(missing(),xs,1n+i),i,v)),
    stored(xs,i,v))

law assigned:
  for +xs: Rows()
  for +node: Nat
  for +proof: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,node,proof),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,node,proof) == S.Good{final(xs,S.bits64(node),S.bits64(proof))} : S.Value}
