import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./RelativeCache.bend as K
import ./Semantics.bend as S

# One query with its two recursive positions left open. The part after
# the choice of the memo shift reads that shift as a variable.
def core(+check: Bool,child: G.Expr,fields: G.Expr) -> G.Expr:
  G.Let{7n, G.Call{1n, G.Let{4n, G.Name{0n}, G.Let{5n, G.Name{1n}, G.Let{6n, G.Name{3n}, K.guard(check,1n,N.relative_get())}}}},
    G.If{G.Binary{S.Ne{}, G.Name{7n}, G.Integer{0n}}, G.Block{G.Return{G.Pair{G.Binary{S.Eq{}, G.Name{7n}, G.Integer{2n}}, G.Name{0n}}}},
    G.Let{8n, G.Let{8n, G.Name{1n}, G.Second{G.Pair{G.Index{G.Member{0n, 5n}, G.Name{8n}}, G.Name{8n}}}},
    G.Let{9n, G.Boolean{False{}},
    G.Let{18n, G.Share{G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{0n}}}, G.Constant{0n, 7n}}, G.Pair{G.Binary{S.And{}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{11n}}}, G.Integer{0n}}, G.Binary{S.Or{}, G.Not{G.Name{2n}}, G.Binary{S.SignedLt{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{13n}}}, G.Integer{0n}}}}, G.Name{0n}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{0n}}}, G.Constant{1n, 5n}}, G.If{G.Binary{S.Or{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{9n}}}, G.Constant{2n, 0n}}, G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{9n}}}, G.Constant{3n, 2n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{2n}}}, G.Integer{0n}}}}, G.Call{0n, G.Let{0n, G.Name{0n}, G.Let{1n, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{1n}}}, G.Let{2n, G.Name{2n}, child}}}}, G.Pair{G.Name{9n}, G.Name{0n}}}, G.Block{G.Let{10n, G.Boundary{True{}, 0n},
    G.Let{10n, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{0n}}}, G.Constant{4n, 8n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{3n}}}, G.Integer{0n}}}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{3n}}}, G.Integer{4n}}}}, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{0n}}}, G.Constant{5n, 9n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{3n}}}, G.Integer{0n}}}, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{3n}}}, G.Integer{4n}}}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{0n}}}, G.Constant{6n, 13n}}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{8n}, G.Integer{4n}}}, G.Name{10n}}}},
    G.Let{17n, G.Share{G.Let{15n, G.Boolean{False{}}, G.Let{16n, G.Share{fields}, G.Pair{G.If{G.First{G.Name{16n}}, G.Boolean{True{}}, G.Name{9n}}, G.Second{G.Name{16n}}}}}},
    G.Let{0n, G.Second{G.Name{17n}},
    G.Let{9n, G.First{G.Name{17n}},
    G.Pair{G.Name{9n}, G.Name{0n}}}}}}}}}}},
    G.Let{0n, G.Second{G.Name{18n}},
    G.Let{9n, G.First{G.Name{18n}},
    G.Let{0n, G.Call{3n, G.Let{19n, G.Name{0n}, G.Let{20n, G.Name{1n}, G.Let{21n, G.Name{3n}, G.Let{22n, G.Name{9n}, K.guard(check,3n,N.relative_set())}}}}},
    G.Return{G.Pair{G.Name{9n}, G.Name{0n}}}}}}}}}}}

def region(+check: Bool,child: G.Expr,fields: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{1n}, G.Length{G.Member{0n, 5n}}}}, G.Block{G.Return{G.Pair{G.Boolean{False{}}, G.Name{0n}}}},
    G.Let{3n, G.Integer{8n},
    G.Let{3n, G.If{G.Name{2n}, G.Integer{10n}, G.Name{3n}}, core(check,child,fields)}}}

def loop(n: Nat,links: Nat,child: G.Expr) -> G.Expr:
  G.short_fold(n,0n,10n,15n,16n,N.relative_gate(),G.plug(N.relative_step(),links,child))

def visit(child: G.Expr,rest: G.Expr) -> G.Expr:
  +out : G.Expr = G.Pair{G.Name{15n},G.Name{0n}}
  G.If{N.relative_gate(),G.Let{16n,G.plug(N.relative_step(),0n,child),G.Let{10n,G.Second{G.Name{16n}},
    G.Let{15n,G.First{G.First{G.Name{16n}}},G.Let{0n,G.Second{G.First{G.Name{16n}}},G.If{G.Name{15n},out,rest}}}}},out}

def input(r: S.Value,i: S.Value,b: S.Value,env: G.Env) -> G.Env:
  G.Bind{2n,b,G.Bind{1n,i,G.Bind{0n,r,env}}}

def submit(child: G.Expr,p: S.Policy,env: G.Env,+r: S.Value,+key: S.Value,+b: S.Value) -> S.Value:
  S.seq(r,S.seq(key,S.seq(b,G.execute(child,input(r,key,b,env),p))))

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

def lt(v: S.Value) -> S.Value:
  S.binary(S.SignedLt{},S.Exact{},v,S.word(0n))

# The kind callee answers zero outside the table.
def kind(+r: S.Value,+i: S.Value) -> S.Value:
  S.seq(r,S.seq(i,S.choose(either(lt(i),S.binary(S.SignedGe{},S.Exact{},i,S.length(S.member(r,5n)))),S.word(0n),
    column(r,5n,i,0n))))

def settle(w: S.Value) -> S.Value:
  S.chain(S.chain(w,+t => S.apply(~S.pair,S.choose(S.first(t),S.bit(True{}),S.bit(False{})),S.second(t))),
    +u => S.bind(S.second(u),+r => S.bind(S.first(u),+b => S.apply(~S.pair,b,r))))

def start(+r: S.Value,+v: S.Value,z: S.Value) -> S.Value:
  +k = column(r,5n,v,0n)
  +d = column(r,5n,v,3n)
  +head = S.widen32(column(r,4n,d,4n))
  S.choose(both(eq(k,8n),ge(d)),head,S.choose(both(eq(k,9n),ge(d)),head,S.choose(eq(k,13n),column(r,5n,v,4n),z)))

def arms(+r: S.Value,+own: S.Value,+k: S.Value,length: S.Value,pool: S.Value,+a: S.Value,n: S.Value,
         child: S.Value,scan: S.Value) -> S.Value:
  S.choose(eq(k,7n),S.apply(~S.pair,both(ge(length),either(S.invert(own),lt(pool))),r),
    S.choose(eq(k,5n),S.choose(either(eq(a,0n),both(eq(a,2n),ge(n))),child,S.apply(~S.pair,S.bit(False{}),r)),scan))

def scope(k: S.Value,c: S.Value,v: S.Value,env: G.Env) -> G.Env:
  G.Bind{9n,S.bit(False{}),G.Bind{8n,v,G.Bind{7n,c,G.Bind{3n,k,G.Bind{3n,S.word(8n),env}}}}}

def enter(+z: S.Value,j: S.Value,env: G.Env) -> G.Env:
  G.Bind{15n,S.bit(False{}),G.Bind{10n,j,G.Bind{10n,z,env}}}

def branch(+r: S.Value,+own: S.Value,+v: S.Value,child: S.Value,scan: @+z: S.Value -> @+j: S.Value -> S.Value) -> S.Value:
  arms(r,own,column(r,5n,v,0n),column(r,5n,v,11n),column(r,5n,v,13n),column(r,5n,v,9n),column(r,5n,v,2n),
    child,S.bind(S.boundary(True{},0n),+z => S.bind(start(r,v,z),+j => settle(scan(z,j)))))
