import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./ImageTypeRule.bend as X
import ./GuardRule.bend as G

# A negative key is a short circuit. For any other key the caller
# reads its own type row before forwarding the selected element key.
def select(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> X.Reply:
  Bool.pick(X.Reply,Nat.is_ne(S.cell(row,0n),5n),X.Flagged{False{},ys},
    Bool.pick(X.Reply,Nat.is_ne(S.cell(row,9n),3n),X.Flagged{False{},ys},
      G.run(p,xs,ys,S.cell(row,1n))))

def run(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> X.Reply:
  Bool.pick(X.Reply,Cmp.is_lt(Z.compare(i,0n)),X.Flagged{False{},ys},
    Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),select(p,xs,ys,S.row_at(ys,i)),X.Failed{}))

def result(p: S.Policy,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  X.value(xs,run(p,xs,ys,i))
