import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S
import ./StorageCache.bend as K

# One query with its two recursive positions left open. The memo shift
# is a parameter, so aligning the two sides never expands a memo mask.
def region(+check: Bool,+k: Nat,child: G.Expr,fields: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{1n}, G.Length{G.Member{0n, 5n}}}}, G.Block{G.Return{G.Pair{G.Boolean{True{}}, G.Name{0n}}}},
    G.Let{5n, G.Call{1n, G.Let{2n, G.Name{0n}, G.Let{3n, G.Name{1n}, G.Let{4n, G.Integer{k}, K.guard(check,1n,N.storage_get())}}}},
    G.If{G.Binary{S.Ne{}, G.Name{5n}, G.Integer{0n}}, G.Block{G.Return{G.Pair{G.Binary{S.Eq{}, G.Name{5n}, G.Integer{2n}}, G.Name{0n}}}},
    G.Let{6n, G.Let{6n, G.Name{1n}, G.Second{G.Pair{G.Index{G.Member{0n, 5n}, G.Name{6n}}, G.Name{6n}}}},
    G.Let{7n, G.Boolean{True{}},
    G.Let{15n, G.Share{G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{0n, 3n}}, G.Pair{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{10n}}}, G.Integer{0n}}, G.Name{0n}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{1n, 7n}}, G.Pair{G.Binary{S.Ne{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{11n}}}, G.Integer{0n}}, G.Name{0n}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{2n, 5n}}, G.If{G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{9n}}}, G.Constant{3n, 0n}}, G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{9n}}}, G.Constant{4n, 2n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{2n}}}, G.Integer{0n}}}}, G.Call{0n, G.Let{0n, G.Name{0n}, G.Let{1n, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{1n}}}, child}}}, G.Pair{G.Boolean{False{}}, G.Name{0n}}}, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{5n, 9n}}, G.Binary{S.Ne{}, G.Binary{S.BitAnd{64n}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{5n}}}, G.NamedPower{6n, 31n}}, G.Integer{0n}}}, G.Pair{G.Boolean{False{}}, G.Name{0n}}, G.Block{G.Let{8n, G.Boundary{True{}, 0n},
    G.Let{8n, G.If{G.Binary{S.And{}, G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{7n, 8n}}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{5n, 9n}}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{3n}}}, G.Integer{0n}}}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{3n}}}, G.Integer{4n}}}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{0n}}}, G.Constant{8n, 13n}}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{6n}, G.Integer{4n}}}, G.Name{8n}}},
    G.Let{14n, G.Share{G.Let{12n, G.Boolean{False{}}, G.Let{13n, G.Share{fields}, G.Pair{G.If{G.First{G.Name{13n}}, G.Boolean{False{}}, G.Name{7n}}, G.Second{G.Name{13n}}}}}},
    G.Let{0n, G.Second{G.Name{14n}},
    G.Let{7n, G.First{G.Name{14n}},
    G.Pair{G.Name{7n}, G.Name{0n}}}}}}}}}}}}},
    G.Let{0n, G.Second{G.Name{15n}},
    G.Let{7n, G.First{G.Name{15n}},
    G.Let{0n, G.Call{2n, G.Let{16n, G.Name{0n}, G.Let{17n, G.Name{1n}, G.Let{18n, G.Integer{k}, G.Let{19n, G.Name{7n}, K.guard(check,2n,N.storage_set())}}}}},
    G.Return{G.Pair{G.Name{7n}, G.Name{0n}}}}}}}}}}}}

def loop(n: Nat,links: Nat,child: G.Expr) -> G.Expr:
  G.short_fold(n,0n,8n,12n,13n,N.storage_gate(),G.plug(N.storage_step(),links,child))

def visit(child: G.Expr,rest: G.Expr) -> G.Expr:
  +out : G.Expr = G.Pair{G.Name{12n},G.Name{0n}}
  G.If{N.storage_gate(),G.Let{13n,G.plug(N.storage_step(),0n,child),G.Let{8n,G.Second{G.Name{13n}},
    G.Let{12n,G.First{G.First{G.Name{13n}}},G.Let{0n,G.Second{G.First{G.Name{13n}}},G.If{G.Name{12n},out,rest}}}}},out}

def input(r: S.Value,i: S.Value,env: G.Env) -> G.Env:
  G.Bind{1n,i,G.Bind{0n,r,env}}

def submit(child: G.Expr,p: S.Policy,env: G.Env,+r: S.Value,+key: S.Value) -> S.Value:
  S.seq(r,S.seq(key,G.execute(child,input(r,key,env),p)))

def column(r: S.Value,table: Nat,v: S.Value,k: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,table),S.apply(~S.pair,v,S.word(k)))

def borrow(r: S.Value,table: Nat,+i: S.Value) -> S.Value:
  S.bind(i,+at => S.second(S.apply(~S.pair,S.apply(~S.index,S.member(r,table),at),at)))

def eq(v: S.Value,k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},v,S.word(k))

def ne(v: S.Value,k: Nat) -> S.Value:
  S.binary(S.Ne{},S.Exact{},v,S.word(k))

def ge(v: S.Value) -> S.Value:
  S.binary(S.SignedGe{},S.Exact{},v,S.word(0n))

def either(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},a,b)

def both(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

# The fold reports whether it stopped. The answer is its negation.
def settle(w: S.Value) -> S.Value:
  S.chain(S.chain(w,+t => S.apply(~S.pair,S.choose(S.first(t),S.bit(False{}),S.bit(True{})),S.second(t))),
    +u => S.bind(S.second(u),+r => S.bind(S.first(u),+b => S.apply(~S.pair,b,r))))

def start(+r: S.Value,+v: S.Value,z: S.Value) -> S.Value:
  +k = column(r,5n,v,0n)
  +d = column(r,5n,v,3n)
  S.choose(both(either(eq(k,8n),eq(k,9n)),ge(d)),S.widen32(column(r,4n,d,4n)),
    S.choose(eq(k,13n),column(r,5n,v,4n),z))

def arms(+r: S.Value,+k: S.Value,storage: S.Value,length: S.Value,+a: S.Value,n: S.Value,flags: S.Value,
         child: S.Value,scan: S.Value) -> S.Value:
  +no = S.apply(~S.pair,S.bit(False{}),r)
  S.choose(eq(k,3n),S.apply(~S.pair,eq(storage,0n),r),
    S.choose(eq(k,7n),S.apply(~S.pair,ne(length,0n),r),
      S.choose(eq(k,5n),S.choose(either(eq(a,0n),both(eq(a,2n),ge(n))),child,no),
        S.choose(both(eq(k,9n),ne(S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(31n)),0n)),no,scan))))

def scope(c: S.Value,v: S.Value,env: G.Env) -> G.Env:
  G.Bind{7n,S.bit(True{}),G.Bind{6n,v,G.Bind{5n,c,env}}}

def enter(+z: S.Value,j: S.Value,env: G.Env) -> G.Env:
  G.Bind{12n,S.bit(False{}),G.Bind{8n,j,G.Bind{8n,z,env}}}

def branch(+r: S.Value,+v: S.Value,child: S.Value,scan: @+z: S.Value -> @+j: S.Value -> S.Value) -> S.Value:
  arms(r,column(r,5n,v,0n),column(r,5n,v,10n),column(r,5n,v,11n),column(r,5n,v,9n),column(r,5n,v,2n),column(r,5n,v,5n),
    child,S.bind(S.boundary(True{},0n),+z => S.bind(start(r,v,z),+j => settle(scan(z,j)))))
