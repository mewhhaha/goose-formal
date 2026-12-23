import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./IntervalSpec.bend as I

# Whether some alternative of a place names the parameter of the frame and
# holds a root that some cell of the frame refers to. None is a failed step.
def Answer() -> Data:
  Maybe<&2,Bool>

def need(ok: Bool, r: Answer()) -> Answer():
  Bool.pick(Answer(),ok,r,None{})

def either(a: Answer(), b: Answer()) -> Answer():
  match a:
    case None{}: None{}
    case Some{True{}}: Some{True{}}
    case Some{False{}}: b

# The search of a cell's set ends the walk when it finds a row.
def found(r: I.Reply, next: Answer()) -> Answer():
  match r:
    case I.Broken{}: None{}
    case I.Missing{}: next
    case I.At{i}: Bool.pick(Answer(),Cmp.is_ge(Z.compare(i,0n)),Some{True{}},next)

def wide(xs: List<&2,List<&2,Nat>>, i: Nat, k: Nat) -> Nat:
  D.wide(S.cell(S.row_at(xs,i),k))

# The cells of the frame, from cell i. Each names a set in column 4 and
# the next cell in column 18.
def cells(k: Nat, +n: Nat, +p: S.Policy, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +root: Nat, +i: Nat) -> Answer():
  match k:
    case 0n: None{}
    case 1n+j:
      Bool.pick(Answer(),Cmp.is_ge(Z.compare(i,0n)),need(Nat.is_lt(i,S.rows(cs)),
        found(I.find(n,p,sets,xs,wide(cs,i,4n),root),cells(j,n,p,sets,xs,cs,root,wide(cs,i,18n)))),Some{False{}})

# The alternatives of the place, from alternative i. Each holds a root in
# column 0 and the next alternative in column 4. The cells are read only
# when the root's parameter is the frame.
def alternatives(k: Nat, +m: Nat, +n: Nat, +p: S.Policy, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
                 +frames: List<&2,List<&2,Nat>>, +frame: Nat, +i: Nat) -> Answer():
  match k:
    case 0n: None{}
    case 1n+j:
      +row = S.row_at(xs,D.wide(i))
      +root = S.cell(row,0n)
      +next = alternatives(j,m,n,p,roots,sets,xs,cs,frames,frame,S.cell(row,4n))
      Bool.pick(Answer(),Cmp.is_ge(Z.compare32(i,0n)),need(Nat.is_lt(D.wide(i),S.rows(xs)),
        Bool.pick(Answer(),Nat.is_ne(root,0n),need(Nat.is_lt(D.wide(root),S.rows(roots)),
          Bool.pick(Answer(),Nat.is_eq(wide(roots,D.wide(root),1n),frame),either(need(Nat.is_lt(frame,S.rows(frames)),
            cells(m,n,p,sets,xs,cs,D.wide(root),S.cell(S.row_at(frames,frame),16n))),next),next)),next)),Some{False{}})

def walk(k: Nat, m: Nat, n: Nat, p: S.Policy, roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, cs: List<&2,List<&2,Nat>>,
         frames: List<&2,List<&2,Nat>>, +place: Nat, frame: Nat) -> Answer():
  need(Nat.is_lt(place,S.rows(sets)),alternatives(k,m,n,p,roots,sets,xs,cs,frames,frame,S.cell(S.row_at(sets,place),0n)))

# Each walk may visit every row of its table once. The nested search has
# its own limit of 65 rounds.
def result(p: S.Policy, +roots: List<&2,List<&2,Nat>>, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
           +frames: List<&2,List<&2,Nat>>, place: Nat, frame: Nat) -> Answer():
  walk(1n+S.rows(xs),1n+S.rows(cs),S.paced(S.rows(xs),65n),p,roots,sets,xs,cs,frames,S.bits64(place),S.bits64(frame))

def value(r: Answer()) -> S.Value:
  match r:
    case None{}: S.Fault{}
    case Some{b}: S.bit(b)
