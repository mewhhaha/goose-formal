import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./PrefixSearch.bend as P
import ./RowSlot.bend as R
import ./SlotAppend.bend as A

# The set of length relations of a bound state: a table and the count of
# its rows in use. A relation says that one array is at most as long as
# another, or as long as it when the relation is not ordered.
def record(t: S.Value, n: Nat) -> S.Value:
  S.put(4n,t,S.put(17n,S.word(n),S.blank()))

def flag(b: Bool) -> Nat:
  Bool.pick(Nat,b,1n,0n)

type Relation is Data:
  Relation{a: Nat, f: Nat, i: Bool, b: Nat, g: Nat, j: Bool, ordered: Bool, stable: Bool}

# The marks for immediate slices do not count for equality.
def rule(l: Relation) -> P.Rule:
  match l:
    case Relation{a,f,i,b,g,j,o,s}: P.Related{a,f,b,g,o,s}

def cells(l: Relation) -> List<&2,Nat>:
  match l:
    case Relation{a,f,i,b,g,j,o,s}: [a,f,flag(i),b,g,flag(j),flag(o),flag(s)]

# An array without a symbol, or the same array twice, is not recorded.
def void(l: Relation) -> Bool:
  match l:
    case Relation{+a,f,i,+b,g,j,o,s}: Bool.or(Bool.or(A.negative(a),A.negative(b)),Bool.and(Nat.is_eq(a,b),Nat.is_eq(f,g)))

def full(+n: Nat) -> Bool:
  Cmp.is_ge(Z.compare(n,8n))

def known(+xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Relation) -> Bool:
  P.seen(rule(l),xs,n,[])

def skips(+xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Relation) -> Bool:
  Bool.or(void(l),Bool.or(known(xs,n,l),full(n)))

# A new relation is lost only when the set is full.
def lost(+xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Relation) -> Bool:
  Bool.or(void(l),Bool.and(Bool.not(known(xs,n,l)),full(n)))

def after(+xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Relation) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,skips(xs,n,l),xs,R.placed(Nat.is_lt(n,S.rows(xs)),xs,n,cells(l)))

def size(+xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Relation) -> Nat:
  Bool.pick(Nat,skips(xs,n,l),n,1n+n)

# Read a returned record without assuming that it is one.
def found(rows: S.Value, count: S.Value, +l: Relation) -> Bool:
  match rows count:
    case S.Good{S.Table{ys}} S.Good{S.Word{k}}: known(ys,k,l)
    case _ _: False{}

def holds(+v: S.Value, +l: Relation) -> Bool:
  found(S.member(v,4n),S.member(v,17n),l)

def entry(v: S.Value, i: Nat) -> Maybe<&2,List<&2,Nat>>:
  A.row(S.member(v,4n),i)

# The same update with the checks of the program.
def store(reuse: Bool, table: S.Value, fresh: S.Value) -> S.Value:
  S.choose(S.bit(reuse),table,fresh)

def count(+r: S.Value, +p: S.Policy) -> S.Value:
  S.update(S.calculate(S.Plus{},False{},p,S.member(r,17n),S.word(1n)),r,17n)

def edited(+r: S.Value, +p: S.Policy) -> S.Value:
  S.seq(r,count(r,p))

def guarded(skip: Bool, +seen: S.Value, top: Bool, +stay: S.Value, go: S.Value) -> S.Value:
  S.choose(S.bit(skip),stay,S.choose(seen,stay,S.choose(S.bit(top),stay,go)))

def written(+xs: List<&2,List<&2,Nat>>, +n: Nat, +cs: List<&2,Nat>, +p: S.Policy) -> S.Value:
  edited(S.update(store(A.spare(n,S.rows(xs)),R.revised(cs,S.table(xs),n,0n),S.table(R.appended(xs,cs))),record(S.table(xs),n),4n),p)

def body(+xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Relation, +seen: S.Value, +p: S.Policy) -> S.Value:
  guarded(void(l),seen,full(n),record(S.table(xs),n),written(xs,n,cells(l),p))

def result(+xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Relation, +p: S.Policy) -> S.Value:
  body(xs,n,l,P.start(rule(l),xs,n,[],p),p)
