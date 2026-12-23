import Base
import ./RowPush.bend as P
import ./Semantics.bend as S
import ./TypeLink.bend as T

# The source steps of type_index_sync under either arithmetic policy. The
# record keeps the types in field 5, the buckets in 16, the links in 17
# and the number of indexed types in 18.
def identity(+policy: S.Policy, +k: S.Value, +e: S.Value, +c: S.Value, +f: S.Value, +d: S.Value) -> S.Value:
  +prime = S.magnitude([51n,3n,0n,0n,0n,32n])
  S.bind(d, +d => S.bind(S.choose(S.binary(S.Eq{},policy,k,S.word(5n)),S.boundary(True{},0n),d), +d =>
  S.bind(S.binary(S.Multiply{64n},policy,S.binary(S.BitXor{64n},policy,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),k),prime), +h =>
  S.bind(S.binary(S.BitXor{64n},policy,h,S.apply(~S.shr,h,S.word(29n))), +h =>
  S.bind(S.binary(S.Multiply{64n},policy,S.binary(S.BitXor{64n},policy,h,e),prime), +h =>
  S.bind(S.binary(S.BitXor{64n},policy,h,S.apply(~S.shr,h,S.word(29n))), +h =>
  S.bind(S.binary(S.Multiply{64n},policy,S.binary(S.BitXor{64n},policy,h,c),prime), +h =>
  S.bind(S.binary(S.BitXor{64n},policy,h,S.apply(~S.shr,h,S.word(29n))), +h =>
  S.bind(S.binary(S.Multiply{64n},policy,S.binary(S.BitXor{64n},policy,h,f),prime), +h =>
  S.bind(S.binary(S.BitXor{64n},policy,h,S.apply(~S.shr,h,S.word(29n))), +h =>
  S.bind(S.binary(S.Multiply{64n},policy,S.binary(S.BitXor{64n},policy,h,d),prime), +h =>
  S.bind(S.binary(S.BitXor{64n},policy,h,S.apply(~S.shr,h,S.word(29n))), +h =>
    S.checked_signed(policy,63n,S.apply(~S.shr,h,S.word(1n)))))))))))))))

def key(+policy: S.Policy, +t: S.Value) -> S.Value:
  +k = S.member(t,0n)
  +e = S.member(t,1n)
  +c = S.member(t,2n)
  +f = S.member(t,5n)
  +d = S.member(t,3n)
  S.seq(t,S.seq(k,S.seq(e,S.seq(c,S.seq(f,S.seq(d,identity(policy,k,e,c,f,d)))))))

def hash(+policy: S.Policy, +r: S.Value, +i: S.Value) -> S.Value:
  S.seq(r,S.seq(i,key(policy,S.apply(~S.index,S.member(r,5n),i))))

def next(+policy: S.Policy, i: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},policy,i,S.word(1n))

# What type_link asks of the row and of the bucket that its hash selects.
def allowed(+policy: S.Policy, +r: S.Value, +i: S.Value) -> S.Value:
  +a = S.member(r,16n)
  +b = S.member(r,17n)
  +k = S.binary(S.BitAnd{64n},policy,S.apply(~S.column,b,S.apply(~S.pair,i,S.word(1n))),
    S.calculate(S.Minus{},False{},policy,S.length(a),S.word(1n)))
  +last = S.apply(~S.column,a,S.apply(~S.pair,k,S.word(1n)))
  S.binary(S.And{},policy,S.binary(S.Lt{},policy,i,S.length(b)),
    S.binary(S.And{},policy,S.binary(S.SignedGt{},policy,S.length(a),S.word(0n)),
      S.binary(S.Or{},policy,S.binary(S.SignedLt{},policy,last,S.word(0n)),
        S.binary(S.And{},policy,S.binary(S.Lt{},policy,last,S.length(b)),
          S.binary(S.Or{},policy,S.binary(S.SignedLt{},policy,last,i),
            S.check_path(S.apply(~S.column,a,S.apply(~S.pair,k,S.word(0n))),b,0n,False{},S.Always{}))))))

# A guarded call also checks the precondition of its callee.
def link(guard: Bool, +policy: S.Policy, +r: S.Value, +i: S.Value) -> S.Value:
  match guard:
    case False{}: T.source(r,i,policy)
    case True{}: S.seq(r,S.seq(i,S.choose(allowed(policy,r,i),T.steps(r,i,policy),S.Fault{})))

# Double the number of buckets until two of them fit every type.
def sizes(n: Nat, +policy: S.Policy, +types: S.Value, +x: S.Value) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+n:
      S.choose(S.binary(S.SignedLt{},policy,x,S.binary(S.SignedMul{False{}},policy,S.word(2n),S.length(types))),
        S.chain(S.binary(S.ShiftLeft{64n},policy,x,S.word(1n)), +x => sizes(n,policy,types,x)),x)

# Link the rows from i up to the limit again.
def relinks(+guard: Bool, n: Nat, +policy: S.Policy, +r: S.Value, +i: S.Value, +limit: S.Value) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+n:
      S.choose(S.binary(S.SignedLt{},policy,i,limit),
        S.chain(link(guard,policy,r,i), +r => S.bind(next(policy,i), +i => relinks(guard,n,policy,r,i,limit))),r)

def cleared(+r: S.Value) -> S.Value:
  S.update(S.clear(S.member(r,16n)),r,16n)

def refilled(+r: S.Value, size: S.Value) -> S.Value:
  S.update(S.apply(~S.resize,S.member(r,16n),S.apply(~S.pair,size,
    P.cons(S.boundary(False{},64n),P.cons(S.boundary(False{},64n),P.empty())))),r,16n)

def filling(+guard: Bool, +n: Nat, +policy: S.Policy, +r: S.Value, +size: S.Value) -> S.Value:
  S.chain(cleared(r), +r => S.chain(refilled(r,size), +r =>
    S.bind(S.member(r,18n), +limit => relinks(guard,n,policy,r,S.word(0n),limit))))

def rebuilt(+guard: Bool, +n: Nat, +policy: S.Policy, +r: S.Value) -> S.Value:
  S.bind(sizes(n,policy,S.member(r,5n),S.word(1024n)), +size => filling(guard,n,policy,r,size))

def pushed(+policy: S.Policy, +r: S.Value, +i: S.Value) -> S.Value:
  S.update(S.apply(~S.push_row,S.member(r,17n),
    P.cons(S.boundary(False{},64n),P.cons(hash(policy,r,i),P.empty()))),r,17n)

def added(+guard: Bool, +policy: S.Policy, +r: S.Value) -> S.Value:
  S.bind(S.member(r,18n), +i =>
    S.chain(pushed(policy,r,i), +r => S.chain(link(guard,policy,r,i), +r =>
      S.update(next(policy,S.member(r,18n)),r,18n))))

# Append one row for every type that has none.
def adds(+guard: Bool, n: Nat, +policy: S.Policy, +r: S.Value) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+n:
      S.choose(S.binary(S.SignedLt{},policy,S.member(r,18n),S.length(S.member(r,5n))),
        S.chain(added(guard,policy,r), +r => adds(guard,n,policy,r)),r)

def sync(+guard: Bool, +n: Nat, +policy: S.Policy, +r: S.Value) -> S.Value:
  S.choose(S.binary(S.Eq{},policy,S.member(r,18n),S.length(S.member(r,5n))),r,
    S.chain(S.choose(S.binary(S.SignedLt{},policy,S.length(S.member(r,16n)),S.length(S.member(r,5n))),rebuilt(guard,n,policy,r),r), +r =>
      adds(guard,n,policy,r)))

def record(+types: List<&2,List<&2,Nat>>, buckets: S.Atom, links: S.Atom, count: S.Atom) -> S.Atom:
  S.Field{5n,S.Table{types},S.Field{16n,buckets,S.Field{17n,links,S.Field{18n,count,S.EmptyRecord{}}}}}

# Two continuations that agree on every record agree behind an update.
def chained(v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value,
            same: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value}) -> {S.chain(v,f) == S.chain(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def bound(+v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, same: {f(v) == g(v) : S.Value}) ->
  {S.bind(v,f) == S.bind(v,g) : S.Value}:
  %same : {S.seq(v,f(v)) == S.seq(v,_) : S.Value} {==}

def step(c: S.Value, +w: S.Value, +stay: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value,
         same: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value}) ->
  {S.choose(c,S.chain(w,f),stay) == S.choose(c,S.chain(w,g),stay) : S.Value}:
  %chained(w,f,g,same) : {S.choose(c,S.chain(w,f),stay) == S.choose(c,_,stay) : S.Value} {==}

def input(types: List<&2,List<&2,Nat>>, buckets: List<&2,List<&2,Nat>>, links: List<&2,List<&2,Nat>>, count: Nat) -> S.Value:
  S.put(5n,S.table(types),S.put(16n,S.table(buckets),S.put(17n,S.table(links),S.put(18n,S.word(count),S.blank()))))

def whole(+guard: Bool, +policy: S.Policy, +r: S.Value) -> S.Value:
  S.seq(r,S.seq(r,sync(guard,S.visits(S.member(r,5n)),policy,r)))
