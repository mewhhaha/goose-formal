import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Entry
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def record(xs: Rows()) -> S.Atom:
  S.Field{28n,S.Table{xs},S.EmptyRecord{}}

# A missing function gets -1. Only the selected row receives the key.
def final(+xs: Rows(), +i: Nat, key: Nat) -> S.Atom:
  Bool.pick(S.Atom,Cmp.is_lt(Z.compare(i,0n)),record(xs),
    record(T.written(T.minus(),xs,i,key)))

law assigned:
  for +xs: Rows()
  for +node: Nat
  for +key: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,node,key),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,node,key) == S.Good{final(xs,S.bits64(node),key)} : S.Value}
