import Base
import ./ImageTypeRule.bend as X
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D

# The caller answers 1 for a growing array of fixed-size elements, 2 for
# a value image and 0 otherwise. Every reply carries the revised rows.
type Reply is Data:
  Failed{}
  Staged{stage: Nat, rows: List<&2,List<&2,Nat>>}

def value(xs: List<&2,List<&2,Nat>>,r: Reply) -> S.Value:
  match r:
    case Failed{}: S.Fault{}
    case Staged{n,ys}: S.Good{S.Pair{S.Word{n},D.record(xs,ys)}}

def growing(+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,0n),5n),
    Bool.or(Nat.is_eq(S.cell(row,9n),3n),Nat.is_eq(S.cell(row,9n),4n)))

def graded(r: D.Reply) -> Reply:
  match r:
    case D.Failed{}: Failed{}
    case D.Sized{c,ys}: Staged{Bool.pick(Nat,Nat.is_ne(D.size(c),0n),0n,1n),ys}

# A false self reply may still have changed the rows. The element is
# read again from those rows, not from the ones at entry.
def element(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat) -> D.Reply:
  Bool.pick(D.Reply,Nat.is_lt(i,S.rows(zs)),X.classify(xs,zs,S.cell(S.row_at(zs,i),1n),p),D.Failed{})

def after(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,r: X.Reply) -> Reply:
  match r:
    case X.Failed{}: Failed{}
    case X.Flagged{True{},zs}: Staged{0n,zs}
    case X.Flagged{False{},+zs}: graded(element(p,xs,zs,i))

def imaged(r: X.Reply) -> Reply:
  match r:
    case X.Failed{}: Failed{}
    case X.Flagged{b,zs}: Staged{Bool.pick(Nat,b,2n,0n),zs}

def select(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Reply:
  Bool.pick(Reply,growing(S.row_at(ys,i)),after(p,xs,i,R.run(p,xs,ys,i)),imaged(X.run(p,xs,ys,i)))

# Any key outside the signed bounds has kind zero and is no image.
def run(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Reply:
  Bool.pick(Reply,X.outside(i,ys),Staged{0n,ys},
    Bool.pick(Reply,Nat.is_lt(i,S.rows(ys)),select(p,xs,ys,i),Failed{}))

def result(p: S.Policy,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  value(xs,run(p,xs,ys,i))
