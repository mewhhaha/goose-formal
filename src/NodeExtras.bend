import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./ProbeTable.bend as T
import ./Probing.bend as J
import ./Residue.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z

# The first slot from i on that is free or holds a row with the key.
def scan(n: Nat, +t: J.Table, +m: Nat, +i: Nat) -> Nat:
  match n:
    case 0n: i
    case 1n+k: Bool.pick(Nat,J.stop(t,i),i,scan(k,t,m,N.tick(m,i)))

def pred(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+m: m

# The width of a word and the bits of the factor that spreads a key. Proofs
# keep both as variables, since comparing two hashes would otherwise compute
# them bit by bit.
type Hash is Data:
  Hash{width: Nat, factor: List<&2,Bool>}

def home(h: Hash, +key: Nat, +m: Nat) -> Nat:
  match h:
    case Hash{+w,+f}: K.select(w,K.single(w,32n,f,key),m)

# The slot of a key. The search starts at the hash of the key.
def position(+h: Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat) -> Nat:
  scan(S.rows(slots),J.Index{slots,extras,key},pred(S.rows(slots)),home(h,key,pred(S.rows(slots))))

# Change the only column of one row.
def put(xs: List<&2,List<&2,Nat>>, i: Nat, v: Nat) -> List<&2,List<&2,Nat>>:
  match xs i:
    case Nil{} _: Nil{}
    case row <> rest 0n: S.set_cell(row,0n,v) <> rest
    case row <> rest 1n+n: row <> put(rest,n,v)

def zeros(n: Nat) -> List<&2,List<&2,Nat>>:
  S.repeated_cells(n,[S.Scalar{0n}])

# Enter one row under its node if that is negative.
def enter(+h: Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +i: Nat) -> List<&2,List<&2,Nat>>:
  +node = T.get(extras,i)
  Bool.pick(List<&2,List<&2,Nat>>,Z.high(31n,node),
    put(slots,position(h,slots,extras,B.extend(31n,32n,node)),1n+i),slots)

# Enter n rows from row i on, in ascending order.
def rehash(n: Nat, +h: Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +i: Nat) -> List<&2,List<&2,Nat>>:
  match n:
    case 0n: slots
    case 1n+k: rehash(k,h,enter(h,slots,extras,i),extras,1n+i)

# The first table has 32 slots and every later one twice as many as before.
def capacity(n: Nat) -> Nat:
  match n:
    case 0n: 32n
    case 1n+k:
      +k = k
      Z.twice(1n+k)

# Enter every row in a table that has only zeros.
def refill(+h: Hash, +size: Nat, +extras: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  rehash(S.rows(extras),h,zeros(size),extras,0n)

def rebuilt(+h: Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  refill(h,capacity(S.rows(slots)),extras)

# Rebuild at half load.
def crowded(+slots: List<&2,List<&2,Nat>>, +count: Nat) -> Bool:
  Bool.not(Nat.is_lt(Z.twice(count),S.rows(slots)))

def roomy(+h: Hash, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,crowded(slots,count),rebuilt(h,slots,extras),slots)

# The length of the direct index once it covers id.
def most(+a: Nat, +b: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_lt(a,b),b,a)

def reach(+nodes: Nat, +length: Nat, +id: Nat) -> Nat:
  most(most(most(nodes,1n+id),Z.twice(length)),64n)

def longer(+direct: List<&2,List<&2,Nat>>, +size: Nat) -> List<&2,List<&2,Nat>>:
  S.join_rows(direct,zeros(S.shortfall(S.rows(direct),size)))

def covering(+direct: List<&2,List<&2,Nat>>, +nodes: Nat, +id: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,Nat.is_lt(id,S.rows(direct)),direct,longer(direct,reach(nodes,S.rows(direct),id)))

# A new row names its node. The other fields start at minus one.
def fresh(+id: Nat) -> List<&2,S.Cell>:
  [S.Scalar{B.low(32n,id)},S.Ones{32n},S.Ones{32n},S.Ones{32n},S.Ones{32n},S.Ones{32n},S.Ones{64n}]

def added(+extras: List<&2,List<&2,Nat>>, +id: Nat) -> List<&2,List<&2,Nat>>:
  S.extend_cells(extras,fresh(id))

def record(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>,
           +extras: List<&2,List<&2,Nat>>, +count: Nat) -> S.Value:
  S.put(4n,S.table(nodes),S.put(6n,S.table(slots),S.put(7n,S.table(direct),S.put(8n,S.table(extras),
    S.put(9n,S.word(count),S.blank())))))

# The entry for a node is the number of its row plus one, or zero. A
# negative id is hashed and any other id selects an element of its array.
def entry(+h: Hash, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat) -> Nat:
  Bool.pick(Nat,Z.high(63n,id),T.get(slots,position(h,slots,extras,id)),T.get(direct,id))

# Record the next row under id in the hash table, or in the direct index.
def hashed(+h: Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>,
           +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  +table = roomy(h,slots,extras,count)
  record(nodes,put(table,position(h,table,extras,id),1n+S.rows(extras)),direct,added(extras,id),1n+count)

def indexed(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>,
            +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  record(nodes,slots,put(covering(direct,S.rows(nodes),id),id,1n+S.rows(extras)),added(extras,id),count)

def inserted(+h: Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>,
             +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  S.choose(S.bit(Z.high(63n,id)),hashed(h,nodes,slots,direct,extras,count,id),indexed(nodes,slots,direct,extras,count,id))

# The number of the row and the record afterwards.
def answer(found: Nat, +fresh: Nat, +same: S.Value, +new: S.Value) -> S.Value:
  match found:
    case 0n: S.apply(~S.pair,S.word(fresh),new)
    case 1n+r: S.apply(~S.pair,S.word(r),same)

def result(+h: Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>,
           +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  answer(entry(h,slots,direct,extras,id),S.rows(extras),record(nodes,slots,direct,extras,count),
    inserted(h,nodes,slots,direct,extras,count,id))

def listed(v: S.Value) -> List<&2,List<&2,Nat>>:
  match v:
    case S.Good{S.Table{xs}}: xs
    case _: []

# The answer names a row, the record afterwards has that row as the entry of
# id, and the first column of the row is id again.
def names(+h: Hash, after: S.Atom, +id: Nat) -> Bool:
  match after:
    case S.Pair{S.Word{+row},+r}:
      +extras = listed(S.member(S.Good{r},8n))
      Bool.and(Nat.is_eq(entry(h,listed(S.member(S.Good{r},6n)),listed(S.member(S.Good{r},7n)),extras,id),1n+row),J.accepts(1n+row,extras,id))
    case _: False{}

# An entry of the direct index names a row of the same id. The search checks
# this for a hashed id.
def honest(+direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  Bool.or(Z.high(63n,id),J.accepts(T.get(direct,id),extras,id))
