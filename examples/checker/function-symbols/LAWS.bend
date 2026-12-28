import Base
import ./Capture.bend as C
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Entry
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def record(xs: Rows(), ys: Rows()) -> S.Atom:
  S.Field{29n,S.Table{xs},S.Field{30n,S.Table{ys},S.EmptyRecord{}}}

# A missing function gets a base of -1 and a count of zero. Only the
# selected row receives the two inputs. The arrays can start at different lengths.
def final(+xs: Rows(), +ys: Rows(), +i: Nat, base: Nat, count: Nat) -> S.Atom:
  Bool.pick(S.Atom,Cmp.is_lt(Z.compare(i,0n)),record(xs,ys),
    record(T.written(T.minus(),xs,i,base),T.written(E.zero(),ys,i,count)))

law assigned:
  for +xs: Rows()
  for +ys: Rows()
  for +node: Nat
  for +base: Nat
  for +count: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,ys,node,base,count),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,ys,node,base,count) == S.Good{final(xs,ys,S.bits64(node),base,count)} : S.Value}
