import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowRange.bend as D

# The least constant upper bound that the guard rows give a symbol.
# Columns are declaration ordinals of the guard record.

# A row bounds the symbol itself when its field is negative, its array
# is the constant marker -2, and its size is positive.
def constant(+x: Nat, row: List<&2,Nat>) -> Bool:
  +row = row
  Bool.and(Bool.and(Bool.and(Nat.is_eq(S.cell(row,0n),x),Cmp.is_lt(Z.compare(S.cell(row,1n),0n))),
    S.negative_equal(1n,S.cell(row,3n))),Cmp.is_gt(Z.compare(S.cell(row,4n),0n)))

# The size is positive here, so the bound is its predecessor.
def bound(row: List<&2,Nat>) -> Nat:
  S.difference(64n,S.cell(row,4n),1n)

# No bound yet, or a smaller one. A stored bound is never negative, but
# the test is the one in the program and needs no invariant.
def improves(u: Nat, best: Maybe<&2,Nat>) -> Bool:
  match best:
    case None{}: True{}
    case Some{+b}: Bool.or(Cmp.is_lt(Z.compare(b,0n)),Cmp.is_lt(Z.compare(u,b)))

def least(+u: Nat, +best: Maybe<&2,Nat>) -> Maybe<&2,Nat>:
  Bool.pick(Maybe<&2,Nat>,improves(u,best),Some{u},best)

def update(+x: Nat, +row: List<&2,Nat>, +best: Maybe<&2,Nat>) -> Maybe<&2,Nat>:
  Bool.pick(Maybe<&2,Nat>,constant(x,row),least(bound(row),best),best)

# The program returns -1 when no row bounds the symbol.
def answer(best: Maybe<&2,Nat>) -> S.Atom:
  match best:
    case None{}: S.Limit{True{},0n}
    case Some{b}: S.Word{b}

# Nothing is bounded for a negative symbol or an empty prefix.
def absent(+x: Nat, limit: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(x,0n)),Nat.is_eq(limit,0n))

# Visit the rows before the limit. The specification has no arithmetic
# that can fail and no reads outside the table.
def bounds(n: Nat, +i: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +x: Nat, +best: Maybe<&2,Nat>) -> Maybe<&2,Nat>:
  match n:
    case 0n: best
    case 1n+k: Bool.pick(Maybe<&2,Nat>,Nat.is_lt(i,limit),bounds(k,1n+i,limit,xs,x,update(x,S.row_at(xs,i),best)),best)

def smallest(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat) -> Maybe<&2,Nat>:
  Bool.pick(Maybe<&2,Nat>,absent(x,limit),None{},bounds(S.rows(xs),0n,limit,xs,x,None{}))

# The same fold with the checks of the program.
def fold(n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat, +i: Nat, +best: Maybe<&2,Nat>) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      S.choose(S.bit(Cmp.is_lt(Z.compare(i,limit))),S.within(Nat.is_lt(i,S.rows(xs)),
        S.seq(D.increment(p,i),fold(k,p,xs,limit,x,D.next(i),update(x,S.row_at(xs,i),best)))),S.Good{answer(best)})

def result(+p: S.Policy, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +x: Nat) -> S.Value:
  S.choose(S.bit(absent(x,limit)),S.boundary(True{},0n),fold(1n+S.rows(xs),p,xs,limit,x,0n,None{}))
