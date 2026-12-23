import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./DownSweep.bend as DS

# An append-only column with a separate count in the same record. Rows
# past the count are spare and may be reused before the table grows.
def record(t: S.Value, n: Nat) -> S.Value:
  S.put(1n,t,S.put(14n,S.word(n),S.blank()))

def appended(xs: List<&2,List<&2,Nat>>, x: Nat) -> List<&2,List<&2,Nat>>:
  S.extend_cells(xs,[S.Scalar{x}])

def negative(+x: Nat) -> Bool:
  Cmp.is_lt(Z.compare(x,0n))

def full(+n: Nat) -> Bool:
  Cmp.is_ge(Z.compare(n,32n))

def spare(+n: Nat, +len: Nat) -> Bool:
  Cmp.is_lt(Z.compare(n,len))

# Reuse row n when the signed count is below the length. The store
# checks the unsigned index against the length once more.
def store(reuse: Bool, order: Cmp, ys: List<&2,List<&2,Nat>>, zs: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.bit(reuse),S.within(Cmp.is_lt(order),S.table(ys)),S.table(zs))

def count(+r: S.Value, +p: S.Policy) -> S.Value:
  S.update(S.calculate(S.Plus{},False{},p,S.member(r,14n),S.word(1n)),r,14n)

def edited(+r: S.Value, +p: S.Policy) -> S.Value:
  S.seq(r,count(r,p))

def guarded(skip: Bool, full: Bool, seen: S.Value, p: S.Policy, stay: S.Value, go: S.Value) -> S.Value:
  S.choose(S.binary(S.Or{},p,S.choose(S.bit(skip),S.bit(True{}),S.bit(full)),seen),stay,go)

def body(+xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, seen: S.Value, +p: S.Policy) -> S.Value:
  +old = record(S.table(xs),n)
  t = store(spare(n,S.rows(xs)),Nat.cmp(n,S.rows(xs)),S.replaced(xs,n,0n,x),appended(xs,x))
  guarded(negative(x),full(n),seen,p,old,edited(S.update(t,old,1n),p))

# Reuse the first spare row, or grow by one row when none is left.
def placed(xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat) -> List<&2,List<&2,Nat>>:
  +xs = xs
  Bool.pick(List<&2,List<&2,Nat>>,Nat.is_lt(n,S.rows(xs)),S.replaced(xs,n,0n,x),appended(xs,x))

# A negative key, a full set and a repeated key all change nothing.
def skips(xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat) -> Bool:
  Bool.or(Bool.or(negative(x),full(n)),DS.any(n,xs,x))

def after(xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat) -> List<&2,List<&2,Nat>>:
  +xs = xs
  Bool.pick(List<&2,List<&2,Nat>>,skips(xs,n,x),xs,placed(xs,n,x))

def size(xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat) -> Nat:
  Bool.pick(Nat,skips(xs,n,x),n,1n+n)

# Read a returned record without assuming that it is one.
def found(rows: S.Value, count: S.Value, x: Nat) -> Bool:
  match rows count:
    case S.Good{S.Table{ys}} S.Good{S.Word{k}}: DS.any(k,ys,x)
    case _ _: False{}

def holds(+v: S.Value, x: Nat) -> Bool:
  found(S.member(v,1n),S.member(v,14n),x)

def row(rows: S.Value, i: Nat) -> Maybe<&2,List<&2,Nat>>:
  match rows:
    case S.Good{S.Table{ys}}: Some{S.row_at(ys,i)}
    case _: None{}

def entry(v: S.Value, i: Nat) -> Maybe<&2,List<&2,Nat>>:
  row(S.member(v,1n),i)
