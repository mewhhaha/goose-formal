import Base
import ./ArrayDecision.bend as D
import ./ArrayRange.bend as R
import ./ArraySource.bend as A
import ./Model.bend as Model
import ./Semantics.bend as S
import ./TypeSize.bend as Y
import ./UnsignedQuery.bend as U
import ./Safety.bend as Safety
import ./LAWS.bend as L

def program(xs: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(5n,S.table(xs),S.blank())

def column(xs: List<&2,List<&2,Nat>>, i: S.Value, k: Nat) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,i,S.word(k)))

def negative(id: S.Value) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},id,S.word(0n))

def past(id: S.Value, n: Nat) -> S.Value:
  S.binary(S.SignedGe{},S.Exact{},id,S.word(n))

def width(xs: List<&2,List<&2,Nat>>, i: S.Value, w: Bool) -> S.Value:
  Model.fn465866(program(xs),i,w)

def unsigned(xs: List<&2,List<&2,Nat>>, i: S.Value, w: Bool) -> S.Value:
  Model.fn465703(program(xs),i,w)

def nested(+xs: List<&2,List<&2,Nat>>, +w: Bool, +i: S.Value, +j: S.Value) -> S.Value:
  +n = S.rows(xs)
  outside = R.either(R.either(R.either(negative(i),negative(j)),past(i,n)),past(j,n))
  same = S.binary(S.Eq{},S.Exact{},i,j)
  sizes = A.ne(width(xs,i,w),width(xs,j,w))
  counts = A.ne(column(xs,i,2n),column(xs,j,2n))
  signs = A.ne(unsigned(xs,i,w),unsigned(xs,j,w))
  S.choose(R.either(outside,same),S.bit(False{}),
    A.read(column(xs,i,0n),column(xs,j,0n),+a => +b => A.decide(a,b,sizes,A.ne(i,j),counts,signs)))

def inner(+xs: List<&2,List<&2,Nat>>, +w: Bool, +i: Nat, +j: Nat) ->
  {nested(xs,w,S.word(i),S.word(j)) == S.bit(D.elements(xs,i,j,w)) : S.Value}:
  A.elements(xs,i,j,w,width(xs,S.word(i),w),width(xs,S.word(j),w),
    unsigned(xs,S.word(i),w),unsigned(xs,S.word(j),w),
    Y.measured(xs,i,w),Y.measured(xs,j,w),U.exact(xs,i,S.Exact{}),U.exact(xs,j,S.Exact{}))

def original(xs: List<&2,List<&2,Nat>>, i: Nat, j: Nat, w: Bool) -> S.Value:
  Model.fn501743(program(xs),S.word(i),S.word(j),w)

def source(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool) ->
  {original(xs,i,j,w) == S.bit(D.answer(xs,i,j,w)) : S.Value}:
  A.arrays(~nested,xs,i,j,w,inner(xs,w,S.cell(S.row_at(xs,i),1n),S.cell(S.row_at(xs,j),1n)))

def L.disjoint(xs,i,j,w):
  +xs = xs
  +i = i
  +j = j
  +w = w
  %Equal.sym(S.Value,original(xs,i,j,w),S.bit(D.answer(xs,i,j,w)),source(xs,i,j,w)) :
    {S.predicate(_) == Some{D.answer(xs,i,j,w)} : Maybe<&2,Bool>}
  {==}

def Safety.total(xs,i,j,w):
  +xs = xs
  +i = i
  +j = j
  +w = w
  (D.answer(xs,i,j,w),L.disjoint(xs,i,j,w))
