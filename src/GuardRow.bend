import Base
import ./Semantics.bend as S
import ./PrefixSearch.bend as P
import ./RowSlot.bend as R
import ./SlotAppend.bend as A

# The set of guards of a bound state: a table and the count of its rows
# in use. A guard bounds an index by the length of an array, or by a
# constant when the array is the marker -2.
def record(t: S.Value, n: Nat) -> S.Value:
  S.put(0n,t,S.put(13n,S.word(n),S.blank()))

# Two guards are the same if index, index field, array and array field are.
def rule() -> P.Rule:
  P.Cells{[0n,1n,3n,4n]}

def flag(b: Bool) -> Nat:
  Bool.pick(Nat,b,1n,0n)

type Guard is Data:
  Guard{index: Nat, field: Nat, reference: Bool, array: Nat, part: Nat, slice: Bool}

def key(g: Guard) -> List<&2,Nat>:
  match g:
    case Guard{k,f,r,a,s,i}: [k,f,a,s]

# The last column records that the index is positive. It starts out clear.
def cells(g: Guard) -> List<&2,Nat>:
  match g:
    case Guard{k,f,r,a,s,i}: [k,f,flag(r),a,s,flag(i),0n]

def foreign(+a: Nat) -> Bool:
  Bool.and(A.negative(a),Bool.not(S.negative_equal(1n,a)))

def unnamed(g: Guard) -> Bool:
  match g:
    case Guard{k,f,r,a,s,i}: Bool.or(A.negative(k),foreign(a))

def absent(g: Guard, n: Nat) -> Bool:
  Bool.or(unnamed(g),A.full(n))

def known(+xs: List<&2,List<&2,Nat>>, +n: Nat, g: Guard) -> Bool:
  P.seen(rule(),xs,n,key(g))

# An unnamed index or array, a full set and a repeated guard change nothing.
def skips(+xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Guard) -> Bool:
  Bool.or(absent(g,n),known(xs,n,g))

def after(+xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Guard) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,skips(xs,n,g),xs,R.placed(Nat.is_lt(n,S.rows(xs)),xs,n,cells(g)))

def size(+xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Guard) -> Nat:
  Bool.pick(Nat,skips(xs,n,g),n,1n+n)

# Read a returned record without assuming that it is one.
def found(rows: S.Value, count: S.Value, g: Guard) -> Bool:
  match rows count:
    case S.Good{S.Table{ys}} S.Good{S.Word{k}}: known(ys,k,g)
    case _ _: False{}

def holds(+v: S.Value, g: Guard) -> Bool:
  found(S.member(v,0n),S.member(v,13n),g)

def entry(v: S.Value, i: Nat) -> Maybe<&2,List<&2,Nat>>:
  A.row(S.member(v,0n),i)

# The same update with the checks of the program.
def store(reuse: Bool, table: S.Value, fresh: S.Value) -> S.Value:
  S.choose(S.bit(reuse),table,fresh)

def count(+r: S.Value, +p: S.Policy) -> S.Value:
  S.update(S.calculate(S.Plus{},False{},p,S.member(r,13n),S.word(1n)),r,13n)

def edited(+r: S.Value, +p: S.Policy) -> S.Value:
  S.seq(r,count(r,p))

def guarded(skip: Bool, +seen: S.Value, +stay: S.Value, go: S.Value) -> S.Value:
  S.choose(S.bit(skip),stay,S.choose(seen,stay,go))

def written(+xs: List<&2,List<&2,Nat>>, +n: Nat, +cs: List<&2,Nat>, +p: S.Policy) -> S.Value:
  edited(S.update(store(A.spare(n,S.rows(xs)),R.revised(cs,S.table(xs),n,0n),S.table(R.appended(xs,cs))),record(S.table(xs),n),0n),p)

def body(+xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Guard, +seen: S.Value, +p: S.Policy) -> S.Value:
  guarded(absent(g,n),seen,record(S.table(xs),n),written(xs,n,cells(g),p))

def result(+xs: List<&2,List<&2,Nat>>, +n: Nat, +g: Guard, +p: S.Policy) -> S.Value:
  body(xs,n,g,P.start(rule(),xs,n,key(g),p),p)
