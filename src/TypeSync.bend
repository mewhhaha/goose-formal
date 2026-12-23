import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Mix.bend as M
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeHash.bend as T

# The hash index of a type table. Column zero of a bucket is the first
# row of its chain and column one the last. Column zero of a link is the
# row behind it, column one its hash. A negative row is no row.
type Index is Data:
  Index{buckets: List<&2,List<&2,Nat>>, links: List<&2,List<&2,Nat>>}

# Put row i behind the last row of its bucket.
def put(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat) -> Index:
  +k = O.bucket(a,b,i)
  +last = S.cell(S.row_at(a,k),1n)
  +zs = S.replaced(b,i,0n,S.all_ones(b))
  Bool.pick(Index,Cmp.is_lt(Z.compare(last,0n)),
    Index{S.replaced(S.replaced(a,k,0n,i),k,1n,i),zs},
    Index{S.replaced(a,k,1n,i),S.replaced(zs,last,0n,i)})

# Put the n rows from i on into the buckets.
def relinked(n: Nat, x: Index, +i: Nat) -> Index:
  match n x:
    case 0n Index{a,b}: Index{a,b}
    case 1n+n Index{+a,+b}: relinked(n,put(a,b,i),1n+i)

# The identity of a type is its kind, element, count, flags and
# declaration. An array has no declaration, which the all-ones word at z = 0
# stands for. The constants stay arguments since they are large.
def mixed(+n: Nat, +prime: Nat, +seed: Nat, +t: List<&2,Nat>, +z: Nat) -> Nat:
  B.half(M.fold([S.cell(t,0n),S.cell(t,1n),S.cell(t,2n),S.cell(t,5n),T.last(Nat.is_eq(S.cell(t,0n),5n),S.cell(t,3n),z)],n,prime,29n,seed))

# Append the link of type i, which has no successor yet.
def linked(b: List<&2,List<&2,Nat>>, h: Nat) -> List<&2,List<&2,Nat>>:
  S.extend_cells(b,[S.Ones{64n},S.Scalar{h}])

def appended(n: Nat, +w: Nat, +prime: Nat, +seed: Nat, +z: Nat, +types: List<&2,List<&2,Nat>>, x: Index, +i: Nat) -> Index:
  match n x:
    case 0n Index{a,b}: Index{a,b}
    case 1n+n Index{+a,+b}: appended(n,w,prime,seed,z,types,put(a,linked(b,mixed(w,prime,seed,S.row_at(types,i),z)),i),1n+i)

# Double the number of buckets until there are two for every type.
def capacity(n: Nat, +types: Nat, +x: Nat) -> Nat:
  match n:
    case 0n: x
    case 1n+n: Bool.pick(Nat,Nat.is_lt(x,Z.twice(types)),capacity(n,types,Z.twice(x)),x)

def buckets(+types: Nat) -> List<&2,List<&2,Nat>>:
  S.repeated_cells(capacity(types,types,1024n),[S.Ones{64n},S.Ones{64n}])

def based(+types: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +count: Nat) -> Index:
  Bool.pick(Index,Cmp.is_lt(Z.compare(S.rows(a),S.rows(types))),relinked(count,Index{buckets(S.rows(types)),b},0n),Index{a,b})

# Nothing changes if every type has a link. Otherwise the index is rebuilt
# when there are fewer buckets than types, and the new types are appended.
def synced(+w: Nat, +prime: Nat, +seed: Nat, +z: Nat, +types: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +count: Nat) -> Index:
  Bool.pick(Index,Nat.is_eq(count,S.rows(types)),Index{a,b},
    appended(S.shortfall(count,S.rows(types)),w,prime,seed,z,types,based(types,a,b,count),count))

def record(+types: List<&2,List<&2,Nat>>, x: Index) -> S.Atom:
  match x:
    case Index{a,b}:
      S.Field{5n,S.Table{types},S.Field{16n,S.Table{a},S.Field{17n,S.Table{b},S.Field{18n,S.Word{S.rows(types)},S.EmptyRecord{}}}}}

# Either every type has a link, or the first count types have one and the
# tail of every bucket is among them. A rebuild does not read the buckets.
# With fewer than 2^30 types the number of buckets stays an u32.
def allowed(+types: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +count: Nat) -> S.Value:
  +n = S.rows(types)
  S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(count,n)),
    S.binary(S.And{},S.Exact{},S.bit(Nat.is_eq(S.rows(b),count)),
      S.binary(S.And{},S.Exact{},S.bit(Nat.is_lt(count,n)),
        S.binary(S.And{},S.Exact{},S.bit(Nat.is_eq(S.signed_shift(n,30n),0n)),
          S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(Z.compare(S.rows(a),n))),S.bit(S.beneath(a,count,1n,False{})))))))

# The bucket of row i in an index with s buckets.
def home(+s: Nat, +b: List<&2,List<&2,Nat>>, +i: Nat) -> Nat:
  B.masked(64n,S.cell(S.row_at(b,i),1n),S.difference(64n,s,1n))

def either(m: Maybe<&2,Nat>, here: Bool, n: Nat) -> Maybe<&2,Nat>:
  match m here:
    case Some{i} _: Some{i}
    case None{} True{}: Some{n}
    case None{} False{}: None{}

# The first row from i on and below n that is in bucket k, and the last one.
def first(n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat, +i: Nat) -> Maybe<&2,Nat>:
  match n:
    case 0n: None{}
    case 1n+ +j: either(first(j,s,b,k,i),Bool.and(Nat.is_lt(i,1n+j),Nat.is_eq(home(s,b,j),k)),j)

def last(n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>, +k: Nat) -> Maybe<&2,Nat>:
  match n:
    case 0n: None{}
    case 1n+ +j: Bool.pick(Maybe<&2,Nat>,Nat.is_eq(home(s,b,j),k),Some{j},last(j,s,b,k))

# A cell names a row by its number and no row by a negative number.
def names(+x: Nat, m: Maybe<&2,Nat>) -> Bool:
  match m:
    case None{}: Z.high(63n,x)
    case Some{i}: Nat.is_eq(x,i)

def ends(m: Nat, +n: Nat, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>) -> Bool:
  match m:
    case 0n: True{}
    case 1n+ +k:
      Bool.and(Bool.and(names(S.cell(S.row_at(a,k),0n),first(n,S.rows(a),b,k,0n)),names(S.cell(S.row_at(a,k),1n),last(n,S.rows(a),b,k))),ends(k,n,a,b))

def nexts(m: Nat, +n: Nat, +s: Nat, +b: List<&2,List<&2,Nat>>) -> Bool:
  match m:
    case 0n: True{}
    case 1n+ +i: Bool.and(names(S.cell(S.row_at(b,i),0n),first(n,s,b,home(s,b,i),1n+i)),nexts(i,n,s,b))

# The chain of every bucket holds exactly those of the first n rows whose
# hash selects it, in ascending order. The bucket names its first and last
# row, and every row names the next one of its bucket.
def chained(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat) -> Bool:
  Bool.and(ends(S.rows(a),n,a,b),nexts(n,n,S.rows(a),b))

def chained_in(x: Index, n: Nat) -> Bool:
  match x:
    case Index{a,b}: chained(a,b,n)

# An update starts from chains of the indexed types, or empties them all.
def tidy(+types: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +count: Nat) -> Bool:
  Bool.or(Bool.and(Bool.not(Nat.is_eq(count,S.rows(types))),Cmp.is_lt(Z.compare(S.rows(a),S.rows(types)))),chained(a,b,count))

# A record whose chains hold all of its types.
def orderly(r: S.Atom) -> Bool:
  match r:
    case S.Field{5n,S.Table{types},S.Field{16n,S.Table{a},S.Field{17n,S.Table{b},S.Field{18n,S.Word{+n},_}}}}: Bool.and(Nat.is_eq(n,S.rows(types)),chained(a,b,n))
    case _: False{}

# A record with two buckets for every type, but not more than an u32 counts.
def roomy(r: S.Atom) -> Bool:
  match r:
    case S.Field{5n,S.Table{types},S.Field{16n,S.Table{+a},_}}: Bool.and(Bool.not(Z.high(32n,S.rows(a))),Nat.is_le(Z.twice(S.rows(types)),S.rows(a)))
    case _: False{}
