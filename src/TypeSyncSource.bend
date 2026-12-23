import Base
import ./Goose.bend as G
import ./RowPush.bend as P
import ./Semantics.bend as S
import ./TypeIndex.bend as I

# The captured body of type_index_sync and its meaning, for the function
# itself and for every caller. Slots count from zero in both. The calls are
# numbered from the one of the function, which is base.
def hash_code() -> G.Expr:
  G.Block{G.Let{22n, G.Magnitude{Con{3n, Con{7n, Con{116n, Con{28n, Con{7n, Con{118n, Con{67n, Con{50n, Con{20n, Nil{}}}}}}}}}}},
    G.Let{23n, G.Name{21n},
    G.Let{23n, G.If{G.Binary{S.Eq{}, G.Name{17n}, G.Constant{0n, 5n}}, G.Boundary{True{}, 0n}, G.Name{23n}},
    G.Let{22n, G.Binary{S.Multiply{64n}, G.Binary{S.BitXor{64n}, G.Name{22n}, G.WrapU64{G.Name{17n}}}, G.Magnitude{Con{51n, Con{3n, Con{0n, Con{0n, Con{0n, Con{32n, Nil{}}}}}}}}},
    G.Let{22n, G.Binary{S.BitXor{64n}, G.Name{22n}, G.Shr{G.Name{22n}, G.Integer{29n}}},
    G.Let{22n, G.Binary{S.Multiply{64n}, G.Binary{S.BitXor{64n}, G.Name{22n}, G.WrapU64{G.Name{18n}}}, G.Magnitude{Con{51n, Con{3n, Con{0n, Con{0n, Con{0n, Con{32n, Nil{}}}}}}}}},
    G.Let{22n, G.Binary{S.BitXor{64n}, G.Name{22n}, G.Shr{G.Name{22n}, G.Integer{29n}}},
    G.Let{22n, G.Binary{S.Multiply{64n}, G.Binary{S.BitXor{64n}, G.Name{22n}, G.WrapU64{G.Name{19n}}}, G.Magnitude{Con{51n, Con{3n, Con{0n, Con{0n, Con{0n, Con{32n, Nil{}}}}}}}}},
    G.Let{22n, G.Binary{S.BitXor{64n}, G.Name{22n}, G.Shr{G.Name{22n}, G.Integer{29n}}},
    G.Let{22n, G.Binary{S.Multiply{64n}, G.Binary{S.BitXor{64n}, G.Name{22n}, G.WrapU64{G.Name{20n}}}, G.Magnitude{Con{51n, Con{3n, Con{0n, Con{0n, Con{0n, Con{32n, Nil{}}}}}}}}},
    G.Let{22n, G.Binary{S.BitXor{64n}, G.Name{22n}, G.Shr{G.Name{22n}, G.Integer{29n}}},
    G.Let{22n, G.Binary{S.Multiply{64n}, G.Binary{S.BitXor{64n}, G.Name{22n}, G.WrapU64{G.Name{23n}}}, G.Magnitude{Con{51n, Con{3n, Con{0n, Con{0n, Con{0n, Con{32n, Nil{}}}}}}}}},
    G.Let{22n, G.Binary{S.BitXor{64n}, G.Name{22n}, G.Shr{G.Name{22n}, G.Integer{29n}}},
    G.Return{G.CheckedSigned{63n, G.Shr{G.Name{22n}, G.Integer{1n}}}}}}}}}}}}}}}}}}

def link_code() -> G.Expr:
  G.Block{G.Let{7n, G.Binary{S.BitAnd{64n}, G.Column{G.Member{5n, 17n}, G.Pair{G.Name{6n}, G.Integer{1n}}}, G.Compute{S.Minus{}, False{}, G.Length{G.Member{5n, 16n}}, G.Integer{1n}}},
    G.Let{5n, G.Update{5n, 17n, G.Revise{G.Member{5n, 17n}, G.Pair{G.Name{6n}, G.Pair{G.Integer{0n}, G.Boundary{True{}, 0n}}}}},
    G.Let{8n, G.Column{G.Member{5n, 16n}, G.Pair{G.Name{7n}, G.Integer{1n}}},
    G.If{G.Binary{S.SignedLt{}, G.Name{8n}, G.Integer{0n}}, G.Let{5n, G.Update{5n, 16n, G.Revise{G.Member{5n, 16n}, G.Pair{G.Name{7n}, G.Pair{G.Integer{0n}, G.Name{6n}}}}}, G.Update{5n, 16n, G.Revise{G.Member{5n, 16n}, G.Pair{G.Name{7n}, G.Pair{G.Integer{1n}, G.Name{6n}}}}}},
    G.If{G.Binary{S.SignedLt{}, G.Name{8n}, G.Name{6n}}, G.Let{5n, G.Update{5n, 17n, G.Revise{G.Member{5n, 17n}, G.Pair{G.Name{8n}, G.Pair{G.Integer{0n}, G.Name{6n}}}}}, G.Update{5n, 16n, G.Revise{G.Member{5n, 16n}, G.Pair{G.Name{7n}, G.Pair{G.Integer{1n}, G.Name{6n}}}}}},
    G.Let{9n, G.Boundary{True{}, 0n},
    G.Let{10n, G.Column{G.Member{5n, 16n}, G.Pair{G.Name{7n}, G.Integer{0n}}},
    G.Let{11n, G.Trail{5n, 17n, 0n, True{}, 6n, 9n, 10n},
    G.Let{9n, G.First{G.Name{11n}},
    G.Let{10n, G.Second{G.Name{11n}},
    G.Let{5n, G.Update{5n, 17n, G.Revise{G.Member{5n, 17n}, G.Pair{G.Name{6n}, G.Pair{G.Integer{0n}, G.Name{10n}}}}},
    G.If{G.Binary{S.SignedLt{}, G.Name{9n}, G.Integer{0n}}, G.Update{5n, 16n, G.Revise{G.Member{5n, 16n}, G.Pair{G.Name{7n}, G.Pair{G.Integer{0n}, G.Name{6n}}}}}, G.Update{5n, 17n, G.Revise{G.Member{5n, 17n}, G.Pair{G.Name{9n}, G.Pair{G.Integer{0n}, G.Name{6n}}}}}}}}}}}}}}}}}}

def row_code(+base: Nat) -> G.Expr:
  G.Block{G.Let{16n, G.Index{G.Member{14n, 5n}, G.Name{15n}},
    G.Return{G.Call{3n+base, G.Let{17n, G.Member{16n, 0n}, G.Let{18n, G.Member{16n, 1n}, G.Let{19n, G.Member{16n, 2n}, G.Let{20n, G.Member{16n, 5n}, G.Let{21n, G.Member{16n, 3n}, hash_code()}}}}}}}}}

# Bind one value at a time. Reducing the whole hash at once would copy
# every intermediate word into both of its uses.
def named(v: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, same: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value}) ->
  {S.bind(v,f) == S.bind(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def prime() -> G.Expr:
  G.Magnitude{Con{51n,Con{3n,Con{0n,Con{0n,Con{0n,Con{32n,Nil{}}}}}}}}

def mix(slot: Nat, rest: G.Expr) -> G.Expr:
  G.Let{22n,G.Binary{S.Multiply{64n},G.Binary{S.BitXor{64n},G.Name{22n},G.WrapU64{G.Name{slot}}},prime()},
    G.Let{22n,G.Binary{S.BitXor{64n},G.Name{22n},G.Shr{G.Name{22n},G.Integer{29n}}},rest}}

def round(+policy: S.Policy, +h: S.Value, +x: S.Value, f: @+v:S.Value -> S.Value) -> S.Value:
  S.bind(S.binary(S.Multiply{64n},policy,S.binary(S.BitXor{64n},policy,h,x),S.magnitude([51n,3n,0n,0n,0n,32n])), +h =>
    S.bind(S.binary(S.BitXor{64n},policy,h,S.apply(~S.shr,h,S.word(29n))),f))

def mixed(+slot: Nat, +rest: G.Expr, +policy: S.Policy, +env: G.Env, -g: @+v:S.Value -> S.Value,
          same: @+b:S.Atom -> @+a:S.Atom -> {G.execute(rest,G.Bind{22n,S.Good{a},G.Bind{22n,S.Good{b},env}},policy) == g(S.Good{a}) : S.Value}) ->
  {G.execute(mix(slot,rest),env,policy) == round(policy,G.lookup(env,22n),G.lookup(env,slot),g) : S.Value}:
  named(S.binary(S.Multiply{64n},policy,S.binary(S.BitXor{64n},policy,G.lookup(env,22n),G.lookup(env,slot)),S.magnitude([51n,3n,0n,0n,0n,32n])),
    +v => G.execute(G.Let{22n,G.Binary{S.BitXor{64n},G.Name{22n},G.Shr{G.Name{22n},G.Integer{29n}}},rest},G.Bind{22n,v,env},policy),
    +h => S.bind(S.binary(S.BitXor{64n},policy,h,S.apply(~S.shr,h,S.word(29n))),g),
    +b => named(S.binary(S.BitXor{64n},policy,S.Good{b},S.apply(~S.shr,S.Good{b},S.word(29n))),
      +v => G.execute(rest,G.Bind{22n,v,G.Bind{22n,S.Good{b},env}},policy),g,+a => same(b,a)))

def last() -> G.Expr:
  G.Return{G.CheckedSigned{63n,G.Shr{G.Name{22n},G.Integer{1n}}}}

def folded(+policy: S.Policy, +h: S.Value) -> S.Value:
  S.checked_signed(policy,63n,S.apply(~S.shr,h,S.word(1n)))

def rounds(+policy: S.Policy, +k: S.Value, +e: S.Value, +c: S.Value, +f: S.Value, +raw: S.Atom, +d: S.Atom, +env: G.Env) ->
  {G.execute(mix(17n,mix(18n,mix(19n,mix(20n,mix(23n,last()))))),G.Bind{23n,S.Good{d},G.Bind{23n,S.Good{raw},G.Bind{22n,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),G.Bind{21n,S.Good{raw},G.Bind{20n,f,G.Bind{19n,c,G.Bind{18n,e,G.Bind{17n,k,env}}}}}}}},policy) == round(policy,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),k,+h => round(policy,h,e,+h => round(policy,h,c,+h => round(policy,h,f,+h => round(policy,h,S.Good{d},+h => folded(policy,h)))))) : S.Value}:
  mixed(17n,mix(18n,mix(19n,mix(20n,mix(23n,last())))),policy,G.Bind{23n,S.Good{d},G.Bind{23n,S.Good{raw},G.Bind{22n,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),G.Bind{21n,S.Good{raw},G.Bind{20n,f,G.Bind{19n,c,G.Bind{18n,e,G.Bind{17n,k,env}}}}}}}},+h => round(policy,h,e,+h => round(policy,h,c,+h => round(policy,h,f,+h => round(policy,h,S.Good{d},+h => folded(policy,h))))),+b1 => +a1 => mixed(18n,mix(19n,mix(20n,mix(23n,last()))),policy,G.Bind{22n,S.Good{a1},G.Bind{22n,S.Good{b1},G.Bind{23n,S.Good{d},G.Bind{23n,S.Good{raw},G.Bind{22n,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),G.Bind{21n,S.Good{raw},G.Bind{20n,f,G.Bind{19n,c,G.Bind{18n,e,G.Bind{17n,k,env}}}}}}}}}},+h => round(policy,h,c,+h => round(policy,h,f,+h => round(policy,h,S.Good{d},+h => folded(policy,h)))),+b2 => +a2 => mixed(19n,mix(20n,mix(23n,last())),policy,G.Bind{22n,S.Good{a2},G.Bind{22n,S.Good{b2},G.Bind{22n,S.Good{a1},G.Bind{22n,S.Good{b1},G.Bind{23n,S.Good{d},G.Bind{23n,S.Good{raw},G.Bind{22n,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),G.Bind{21n,S.Good{raw},G.Bind{20n,f,G.Bind{19n,c,G.Bind{18n,e,G.Bind{17n,k,env}}}}}}}}}}}},+h => round(policy,h,f,+h => round(policy,h,S.Good{d},+h => folded(policy,h))),+b3 => +a3 => mixed(20n,mix(23n,last()),policy,G.Bind{22n,S.Good{a3},G.Bind{22n,S.Good{b3},G.Bind{22n,S.Good{a2},G.Bind{22n,S.Good{b2},G.Bind{22n,S.Good{a1},G.Bind{22n,S.Good{b1},G.Bind{23n,S.Good{d},G.Bind{23n,S.Good{raw},G.Bind{22n,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),G.Bind{21n,S.Good{raw},G.Bind{20n,f,G.Bind{19n,c,G.Bind{18n,e,G.Bind{17n,k,env}}}}}}}}}}}}}},+h => round(policy,h,S.Good{d},+h => folded(policy,h)),+b4 => +a4 => mixed(23n,last(),policy,G.Bind{22n,S.Good{a4},G.Bind{22n,S.Good{b4},G.Bind{22n,S.Good{a3},G.Bind{22n,S.Good{b3},G.Bind{22n,S.Good{a2},G.Bind{22n,S.Good{b2},G.Bind{22n,S.Good{a1},G.Bind{22n,S.Good{b1},G.Bind{23n,S.Good{d},G.Bind{23n,S.Good{raw},G.Bind{22n,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),G.Bind{21n,S.Good{raw},G.Bind{20n,f,G.Bind{19n,c,G.Bind{18n,e,G.Bind{17n,k,env}}}}}}}}}}}}}}}},+h => folded(policy,h),+b5 => +a5 => {==})))))

def hashed(+policy: S.Policy, +k: S.Value, +e: S.Value, +c: S.Value, +f: S.Value, d: S.Value, +env: G.Env) ->
  {G.execute(hash_code(),G.Bind{21n,d,G.Bind{20n,f,G.Bind{19n,c,G.Bind{18n,e,G.Bind{17n,k,env}}}}},policy) == I.identity(policy,k,e,c,f,d) : S.Value}:
  match d:
    case S.Fault{}: {==}
    case S.Good{+raw}:
      named(S.choose(S.binary(S.Eq{},policy,k,S.word(5n)),S.boundary(True{},0n),S.Good{raw}),+v => G.execute(mix(17n,mix(18n,mix(19n,mix(20n,mix(23n,last()))))),G.Bind{23n,v,G.Bind{23n,S.Good{raw},G.Bind{22n,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),G.Bind{21n,S.Good{raw},G.Bind{20n,f,G.Bind{19n,c,G.Bind{18n,e,G.Bind{17n,k,env}}}}}}}},policy),
        +d => round(policy,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),k,+h => round(policy,h,e,+h => round(policy,h,c,+h => round(policy,h,f,+h => round(policy,h,d,+h => folded(policy,h)))))),
        +d => rounds(policy,k,e,c,f,raw,d,env))

def framed(+base: Nat, +x: G.Expr) -> G.Expr:
  G.Call{2n+base,G.Let{14n,G.Name{0n},G.Let{15n,G.Name{13n},x}}}

def bounded(+x: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Lt{},G.Name{15n},G.Length{G.Member{14n,5n}}},x,G.Abort{}}

# The precondition of type_hash_of over its own parameters.
def known(+base: Nat, guard: Bool) -> G.Expr:
  match guard:
    case False{}: row_code(base)
    case True{}: bounded(row_code(base))

def call(+base: Nat, +guard: Bool) -> G.Expr:
  framed(base,known(base,guard))

def given(+base: Nat, rest: G.Expr) -> G.Expr:
  G.Call{2n+base,G.Let{14n,G.Name{0n},G.Let{15n,G.Name{13n},G.Block{G.Let{16n,G.Index{G.Member{14n,5n},G.Name{15n}},
    G.Return{G.Call{3n+base,G.Let{17n,G.Member{16n,0n},G.Let{18n,G.Member{16n,1n},G.Let{19n,G.Member{16n,2n},G.Let{20n,G.Member{16n,5n},G.Let{21n,G.Member{16n,3n},rest}}}}}}}}}}}}

def read(+r: S.Value, +i: S.Value, +t: S.Value, v: S.Value) -> S.Value:
  S.seq(r,S.seq(i,S.seq(t,S.seq(S.member(t,0n),S.seq(S.member(t,1n),S.seq(S.member(t,2n),S.seq(S.member(t,5n),S.seq(S.member(t,3n),v))))))))

def opened(+base: Nat, +rest: G.Expr, +policy: S.Policy, +env: G.Env) ->
  {read(G.lookup(env,0n),G.lookup(env,13n),S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),
     G.execute(rest,G.Bind{21n,S.member(S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),3n),G.Bind{20n,S.member(S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),5n),G.Bind{19n,S.member(S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),2n),G.Bind{18n,S.member(S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),1n),G.Bind{17n,S.member(S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),0n),G.Bind{16n,S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),G.Bind{15n,G.lookup(env,13n),G.Bind{14n,G.lookup(env,0n),env}}}}}}}},policy)) == G.execute(given(base,rest),env,policy) : S.Value}:
  {==}

def closed(+policy: S.Policy, +r: S.Value, +i: S.Value) ->
  {read(r,i,S.apply(~S.index,S.member(r,5n),i),I.identity(policy,S.member(S.apply(~S.index,S.member(r,5n),i),0n),S.member(S.apply(~S.index,S.member(r,5n),i),1n),S.member(S.apply(~S.index,S.member(r,5n),i),2n),S.member(S.apply(~S.index,S.member(r,5n),i),5n),S.member(S.apply(~S.index,S.member(r,5n),i),3n))) == I.hash(policy,r,i) : S.Value}:
  {==}

def plain_row(+base: Nat, +policy: S.Policy, +env: G.Env) ->
  {G.execute(call(base,False{}),env,policy) == I.hash(policy,G.lookup(env,0n),G.lookup(env,13n)) : S.Value}:
  +r = G.lookup(env,0n)
  +i = G.lookup(env,13n)
  +t = S.apply(~S.index,S.member(r,5n),i)
  %opened(base,hash_code(),policy,env) : {_ == I.hash(policy,r,i) : S.Value}
  %closed(policy,r,i) : {read(r,i,t,G.execute(hash_code(),G.Bind{21n,S.member(t,3n),G.Bind{20n,S.member(t,5n),G.Bind{19n,S.member(t,2n),G.Bind{18n,S.member(t,1n),G.Bind{17n,S.member(t,0n),G.Bind{16n,t,G.Bind{15n,i,G.Bind{14n,r,env}}}}}}}},policy)) == _ : S.Value}
  %hashed(policy,S.member(t,0n),S.member(t,1n),S.member(t,2n),S.member(t,5n),S.member(t,3n),G.Bind{16n,t,G.Bind{15n,i,G.Bind{14n,r,env}}}) :
    {read(r,i,t,G.execute(hash_code(),G.Bind{21n,S.member(t,3n),G.Bind{20n,S.member(t,5n),G.Bind{19n,S.member(t,2n),G.Bind{18n,S.member(t,1n),G.Bind{17n,S.member(t,0n),G.Bind{16n,t,G.Bind{15n,i,G.Bind{14n,r,env}}}}}}}},policy)) == read(r,i,t,_) : S.Value}
  {==}

# Reading a row already checks its number, so the precondition adds nothing.
def faulted(c: S.Value, +y: S.Value) -> {S.choose(c,S.seq(S.Fault{},y),S.Fault{}) == S.Fault{} : S.Value}:
  match c:
    case S.Fault{}: {==}
    case S.Good{S.Bit{True{}}}: {==}
    case S.Good{S.Bit{False{}}}: {==}
    case S.Good{S.Word{w}}: {==}
    case S.Good{S.Int{width,bits}}: {==}
    case S.Good{S.Float{width,bits}}: {==}
    case S.Good{S.Limit{sign,bits}}: {==}
    case S.Good{S.Power{bits}}: {==}
    case S.Good{S.Flags{xs}}: {==}
    case S.Good{S.Table{rows}}: {==}
    case S.Good{S.Row{cells}}: {==}
    case S.Good{S.PendingRow{cells}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{key,value,rest}}: {==}
    case S.Good{S.Buffer{start,xs}}: {==}
    case S.Good{S.View{i,j,d}}: {==}
    case S.Good{S.Pair{a,b}}: {==}

def inside(ok: Bool, +t: S.Value, +y: S.Value) ->
  {S.choose(S.Good{S.Bit{ok}},S.seq(S.within(ok,t),y),S.Fault{}) == S.seq(S.within(ok,t),y) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def in_table(b: S.Atom, +xs: List<&2,List<&2,Nat>>, +y: S.Value) ->
  {S.choose(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Table{xs}})),S.seq(S.index(S.Table{xs},b),y),S.Fault{}) == S.seq(S.index(S.Table{xs},b),y) : S.Value}:
  match b:
    case S.Word{+w}: inside(Nat.is_lt(w,S.rows(xs)),S.Good{S.Row{S.row_at(xs,w)}},y)
    case S.Bit{+bit}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Bit{bit}},S.length(S.Good{S.Table{xs}})),y)
    case S.Int{+width,+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Int{width,bits}},S.length(S.Good{S.Table{xs}})),y)
    case S.Float{+width,+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Float{width,bits}},S.length(S.Good{S.Table{xs}})),y)
    case S.Limit{+sign,+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Limit{sign,bits}},S.length(S.Good{S.Table{xs}})),y)
    case S.Power{+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Power{bits}},S.length(S.Good{S.Table{xs}})),y)
    case S.Flags{+ws}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Flags{ws}},S.length(S.Good{S.Table{xs}})),y)
    case S.Table{+ws}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Table{ws}},S.length(S.Good{S.Table{xs}})),y)
    case S.Row{+cells}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Row{cells}},S.length(S.Good{S.Table{xs}})),y)
    case S.PendingRow{+cells}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.PendingRow{cells}},S.length(S.Good{S.Table{xs}})),y)
    case S.EmptyRecord{}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.EmptyRecord{}},S.length(S.Good{S.Table{xs}})),y)
    case S.Field{+key,+value,+rest}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Field{key,value,rest}},S.length(S.Good{S.Table{xs}})),y)
    case S.Buffer{+start,+ws}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Buffer{start,ws}},S.length(S.Good{S.Table{xs}})),y)
    case S.View{+u,+v,+w}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.View{u,v,w}},S.length(S.Good{S.Table{xs}})),y)
    case S.Pair{+c,+e}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Pair{c,e}},S.length(S.Good{S.Table{xs}})),y)

def in_view(b: S.Atom, +i: Nat, +n: Nat, +d: List<&2,Nat>, +y: S.Value) ->
  {S.choose(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.View{i,n,d}})),S.seq(S.index(S.View{i,n,d},b),y),S.Fault{}) == S.seq(S.index(S.View{i,n,d},b),y) : S.Value}:
  match b:
    case S.Word{+w}: inside(Nat.is_lt(w,n),S.fetch(d,Nat.add(i,w)),y)
    case S.Bit{+bit}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Bit{bit}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.Int{+width,+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Int{width,bits}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.Float{+width,+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Float{width,bits}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.Limit{+sign,+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Limit{sign,bits}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.Power{+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Power{bits}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.Flags{+ws}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Flags{ws}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.Table{+ws}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Table{ws}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.Row{+cells}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Row{cells}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.PendingRow{+cells}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.PendingRow{cells}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.EmptyRecord{}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.EmptyRecord{}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.Field{+key,+value,+rest}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Field{key,value,rest}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.Buffer{+start,+ws}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Buffer{start,ws}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.View{+u,+v,+w}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.View{u,v,w}},S.length(S.Good{S.View{i,n,d}})),y)
    case S.Pair{+c,+e}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{S.Pair{c,e}},S.length(S.Good{S.View{i,n,d}})),y)

def within(a: S.Atom, +b: S.Atom, +y: S.Value) ->
  {S.choose(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{a})),S.seq(S.index(a,b),y),S.Fault{}) == S.seq(S.index(a,b),y) : S.Value}:
  match a:
    case S.Table{+xs}: in_table(b,xs,y)
    case S.View{+i,+n,+d}: in_view(b,i,n,d,y)
    case S.Bit{+bit}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Bit{bit}})),y)
    case S.Word{+w}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Word{w}})),y)
    case S.Int{+width,+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Int{width,bits}})),y)
    case S.Float{+width,+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Float{width,bits}})),y)
    case S.Limit{+sign,+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Limit{sign,bits}})),y)
    case S.Power{+bits}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Power{bits}})),y)
    case S.Flags{+ws}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Flags{ws}})),y)
    case S.Row{+cells}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Row{cells}})),y)
    case S.PendingRow{+cells}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.PendingRow{cells}})),y)
    case S.EmptyRecord{}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.EmptyRecord{}})),y)
    case S.Field{+key,+value,+rest}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Field{key,value,rest}})),y)
    case S.Buffer{+start,+ws}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Buffer{start,ws}})),y)
    case S.Pair{+c,+e}: faulted(S.binary(S.Lt{},S.Exact{},S.Good{b},S.length(S.Good{S.Pair{c,e}})),y)

def limited(policy: S.Policy, v: S.Value, i: S.Value, +y: S.Value) ->
  {S.choose(S.binary(S.Lt{},policy,i,S.length(v)),S.seq(S.apply(~S.index,v,i),y),S.Fault{}) == S.seq(S.apply(~S.index,v,i),y) : S.Value}:
  match policy v i:
    case S.Exact{} S.Good{+a} S.Good{+b}: within(a,b,y)
    case S.Exact{} S.Fault{} +i: faulted(S.binary(S.Lt{},S.Exact{},i,S.Fault{}),y)
    case S.Exact{} S.Good{+a} S.Fault{}: faulted(S.binary(S.Lt{},S.Exact{},S.Fault{},S.length(S.Good{a})),y)
    case S.Modulo{m} S.Good{+a} S.Good{+b}: within(a,b,y)
    case S.Modulo{m} S.Fault{} +i: faulted(S.binary(S.Lt{},S.Exact{},i,S.Fault{}),y)
    case S.Modulo{m} S.Good{+a} S.Fault{}: faulted(S.binary(S.Lt{},S.Exact{},S.Fault{},S.length(S.Good{a})),y)

def guarded_row(r: S.Value, i: S.Value, +test: S.Value, +e: S.Value, +k: S.Value,
                +same: {S.seq(r,S.seq(i,e)) == S.seq(r,S.seq(i,k)) : S.Value}, +kept: {S.choose(test,k,S.Fault{}) == k : S.Value}) ->
  {S.seq(r,S.seq(i,S.choose(test,e,S.Fault{}))) == S.seq(r,S.seq(i,k)) : S.Value}:
  match r i:
    case S.Fault{} _: {==}
    case S.Good{a} S.Fault{}: {==}
    case S.Good{a} S.Good{b}: %Equal.sym(S.Value,e,k,same) : {S.choose(test,_,S.Fault{}) == k : S.Value}
      kept

def digest(+policy: S.Policy, +t: S.Value) -> S.Value:
  S.seq(S.member(t,0n),S.seq(S.member(t,1n),S.seq(S.member(t,2n),S.seq(S.member(t,5n),S.seq(S.member(t,3n),
    I.identity(policy,S.member(t,0n),S.member(t,1n),S.member(t,2n),S.member(t,5n),S.member(t,3n)))))))

def kept(+test: S.Value, +x: S.Value, +y: S.Value, +same: {x == y : S.Value}, +held: {S.choose(test,x,S.Fault{}) == x : S.Value}) ->
  {S.choose(test,y,S.Fault{}) == y : S.Value}:
  %same : {S.choose(test,_,S.Fault{}) == _ : S.Value}
  held

def digested(+policy: S.Policy, +t: S.Value) -> {S.seq(t,digest(policy,t)) == I.key(policy,t) : S.Value}:
  {==}

def read_key(+policy: S.Policy, +r: S.Value, +i: S.Value) ->
  {S.seq(r,S.seq(i,I.key(policy,S.apply(~S.index,S.member(r,5n),i)))) == I.hash(policy,r,i) : S.Value}:
  {==}

# Keep the values and the body opaque. The kernel would otherwise unfold
# the whole hash on both sides.
def checked_row(+policy: S.Policy, +r: S.Value, +i: S.Value, +e: S.Value, same: {S.seq(r,S.seq(i,e)) == I.hash(policy,r,i) : S.Value}) ->
  {S.seq(r,S.seq(i,S.choose(S.binary(S.Lt{},policy,i,S.length(S.member(r,5n))),e,S.Fault{}))) == I.hash(policy,r,i) : S.Value}:
  +t = S.apply(~S.index,S.member(r,5n),i)
  +test = S.binary(S.Lt{},policy,i,S.length(S.member(r,5n)))
  %read_key(policy,r,i) : {S.seq(r,S.seq(i,S.choose(test,e,S.Fault{}))) == _ : S.Value}
  +plain : {S.seq(r,S.seq(i,e)) == S.seq(r,S.seq(i,I.key(policy,t))) : S.Value} =
    Equal.trans(S.Value,S.seq(r,S.seq(i,e)),I.hash(policy,r,i),S.seq(r,S.seq(i,I.key(policy,t))),same,
      Equal.sym(S.Value,S.seq(r,S.seq(i,I.key(policy,t))),I.hash(policy,r,i),read_key(policy,r,i)))
  guarded_row(r,i,test,e,I.key(policy,t),plain,
    kept(test,S.seq(t,digest(policy,t)),I.key(policy,t),digested(policy,t),limited(policy,S.member(r,5n),i,digest(policy,t))))

def inner(+x: G.Expr, +policy: S.Policy, +env: G.Env) -> S.Value:
  G.execute(x,G.Bind{15n,G.lookup(env,13n),G.Bind{14n,G.lookup(env,0n),env}},policy)

def plain_frame(+base: Nat, +x: G.Expr, +policy: S.Policy, +env: G.Env) ->
  {G.execute(framed(base,x),env,policy) == S.seq(G.lookup(env,0n),S.seq(G.lookup(env,13n),inner(x,policy,env))) : S.Value}:
  {==}

def bounded_frame(+base: Nat, +x: G.Expr, +policy: S.Policy, +env: G.Env) ->
  {S.seq(G.lookup(env,0n),S.seq(G.lookup(env,13n),S.choose(S.binary(S.Lt{},policy,G.lookup(env,13n),S.length(S.member(G.lookup(env,0n),5n))),
     inner(x,policy,env),S.Fault{}))) == G.execute(framed(base,bounded(x)),env,policy) : S.Value}:
  {==}

# The body of the callee is an argument here, so it stays folded.
def bounded_row(+base: Nat, +x: G.Expr, +policy: S.Policy, +env: G.Env,
                same: {G.execute(framed(base,x),env,policy) == I.hash(policy,G.lookup(env,0n),G.lookup(env,13n)) : S.Value}) ->
  {G.execute(framed(base,bounded(x)),env,policy) == I.hash(policy,G.lookup(env,0n),G.lookup(env,13n)) : S.Value}:
  +r = G.lookup(env,0n)
  +i = G.lookup(env,13n)
  +opened : {S.seq(r,S.seq(i,inner(x,policy,env))) == I.hash(policy,r,i) : S.Value} =
    Equal.trans(S.Value,S.seq(r,S.seq(i,inner(x,policy,env))),G.execute(framed(base,x),env,policy),I.hash(policy,r,i),
      Equal.sym(S.Value,G.execute(framed(base,x),env,policy),S.seq(r,S.seq(i,inner(x,policy,env))),plain_frame(base,x,policy,env)),same)
  %bounded_frame(base,x,policy,env) : {_ == I.hash(policy,r,i) : S.Value}
  checked_row(policy,r,i,inner(x,policy,env),opened)

def row(+base: Nat, guard: Bool, +policy: S.Policy, +env: G.Env) ->
  {G.execute(call(base,guard),env,policy) == I.hash(policy,G.lookup(env,0n),G.lookup(env,13n)) : S.Value}:
  match guard:
    case False{}: plain_row(base,policy,env)
    case True{}: bounded_row(base,row_code(base),policy,env,plain_row(base,policy,env))

def small() -> G.Expr:
  G.Binary{S.SignedLt{},G.Name{1n},G.Binary{S.SignedMul{False{}},G.Integer{2n},G.Length{G.Member{0n,5n}}}}

def twice() -> G.Expr:
  G.Binary{S.ShiftLeft{64n},G.Name{1n},G.Integer{1n}}

# The precondition of type_link over its own parameters.
def ready() -> G.Expr:
  G.Binary{S.And{}, G.Binary{S.Lt{}, G.Name{6n}, G.Length{G.Member{5n, 17n}}}, G.Binary{S.And{}, G.Binary{S.SignedGt{}, G.Length{G.Member{5n, 16n}}, G.Integer{0n}}, G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Column{G.Member{5n, 16n}, G.Pair{G.Binary{S.BitAnd{64n}, G.Column{G.Member{5n, 17n}, G.Pair{G.Name{6n}, G.Integer{1n}}}, G.Compute{S.Minus{}, False{}, G.Length{G.Member{5n, 16n}}, G.Integer{1n}}}, G.Integer{1n}}}, G.Integer{0n}}, G.Binary{S.And{}, G.Binary{S.Lt{}, G.Column{G.Member{5n, 16n}, G.Pair{G.Binary{S.BitAnd{64n}, G.Column{G.Member{5n, 17n}, G.Pair{G.Name{6n}, G.Integer{1n}}}, G.Compute{S.Minus{}, False{}, G.Length{G.Member{5n, 16n}}, G.Integer{1n}}}, G.Integer{1n}}}, G.Length{G.Member{5n, 17n}}}, G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Column{G.Member{5n, 16n}, G.Pair{G.Binary{S.BitAnd{64n}, G.Column{G.Member{5n, 17n}, G.Pair{G.Name{6n}, G.Integer{1n}}}, G.Compute{S.Minus{}, False{}, G.Length{G.Member{5n, 16n}}, G.Integer{1n}}}, G.Integer{1n}}}, G.Name{6n}}, G.Chain{5n, 17n, 0n, False{}, S.Always{}, G.Column{G.Member{5n, 16n}, G.Pair{G.Binary{S.BitAnd{64n}, G.Column{G.Member{5n, 17n}, G.Pair{G.Name{6n}, G.Integer{1n}}}, G.Compute{S.Minus{}, False{}, G.Length{G.Member{5n, 16n}}, G.Integer{1n}}}, G.Integer{0n}}}}}}}}}

def body(guard: Bool) -> G.Expr:
  match guard:
    case False{}: link_code()
    case True{}: G.If{ready(),link_code(),G.Abort{}}

def relink(+base: Nat, +guard: Bool) -> G.Expr:
  G.Call{1n+base,G.Let{5n,G.Name{0n},G.Let{6n,G.Name{3n},body(guard)}}}

def later(slot: Nat) -> G.Expr:
  G.Compute{S.Plus{},False{},G.Name{slot},G.Integer{1n}}

def append(+base: Nat, +guard: Bool) -> G.Expr:
  G.Let{13n,G.Member{0n,18n},G.Let{0n,G.Share{G.Update{0n,17n,G.PushRow{G.Member{0n,17n},G.RowCell{G.MaskWord{64n},
    G.RowCell{call(base,guard),G.EmptyRow{}}}}}},
  G.Let{0n,G.Share{G.Call{1n+base,G.Let{5n,G.Name{0n},G.Let{6n,G.Name{13n},body(guard)}}}},
    G.Update{0n,18n,G.Compute{S.Plus{},False{},G.Member{0n,18n},G.Integer{1n}}}}}}

def short() -> G.Expr:
  G.Binary{S.SignedLt{},G.Member{0n,18n},G.Length{G.Member{0n,5n}}}

# Every step only reads the record and its own index.
def relinked(+base: Nat, guard: Bool, policy: S.Policy, +env: G.Env) ->
  {G.execute(relink(base,guard),env,policy) == I.link(guard,policy,G.lookup(env,0n),G.lookup(env,3n)) : S.Value}:
  match guard policy:
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}

def linking(+base: Nat, +guard: Bool) -> G.Expr:
  G.Let{0n,G.Share{G.Call{1n+base,G.Let{5n,G.Name{0n},G.Let{6n,G.Name{13n},body(guard)}}}},
    G.Update{0n,18n,G.Compute{S.Plus{},False{},G.Member{0n,18n},G.Integer{1n}}}}

def counted(+base: Nat, guard: Bool, policy: S.Policy, +env: G.Env) ->
  {G.execute(linking(base,guard),env,policy) ==
   S.chain(I.link(guard,policy,G.lookup(env,0n),G.lookup(env,13n)), +r => S.update(I.next(policy,S.member(r,18n)),r,18n)) : S.Value}:
  match guard policy:
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}
    case True{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}

def pushing(+r: S.Value, h: S.Value) -> S.Value:
  S.update(S.apply(~S.push_row,S.member(r,17n),P.cons(S.boundary(False{},64n),P.cons(h,P.empty()))),r,17n)

def split(+call: G.Expr, +rest: G.Expr, +policy: S.Policy, +r: S.Value, +last: G.Env, at: {G.lookup(last,0n) == r : S.Value}) ->
  {S.bind(S.member(r,18n),+i => S.chain(pushing(r,G.execute(call,G.Bind{13n,i,last},policy)),
      +s => G.execute(rest,G.Bind{0n,s,G.Bind{13n,i,last}},policy))) ==
   G.execute(G.Let{13n,G.Member{0n,18n},G.Let{0n,G.Share{G.Update{0n,17n,G.PushRow{G.Member{0n,17n},G.RowCell{G.MaskWord{64n},
     G.RowCell{call,G.EmptyRow{}}}}}},rest}},last,policy) : S.Value}:
  %at : {S.bind(S.member(_,18n),+i => S.chain(pushing(_,G.execute(call,G.Bind{13n,i,last},policy)),
      +s => G.execute(rest,G.Bind{0n,s,G.Bind{13n,i,last}},policy))) ==
   G.execute(G.Let{13n,G.Member{0n,18n},G.Let{0n,G.Share{G.Update{0n,17n,G.PushRow{G.Member{0n,17n},G.RowCell{G.MaskWord{64n},
     G.RowCell{call,G.EmptyRow{}}}}}},rest}},last,policy) : S.Value}
  {==}

def added(+guard: Bool, +policy: S.Policy, +r: S.Value, +i: S.Value) -> S.Value:
  S.chain(I.link(guard,policy,r,i), +r => S.update(I.next(policy,S.member(r,18n)),r,18n))

def joined(+guard: Bool, +policy: S.Policy, +r: S.Value) ->
  {S.bind(S.member(r,18n),+i => S.chain(pushing(r,I.hash(policy,r,i)),+s => added(guard,policy,s,i))) == I.added(guard,policy,r) : S.Value}:
  {==}

def append_code(+base: Nat, +guard: Bool) -> {G.Let{13n,G.Member{0n,18n},G.Let{0n,G.Share{G.Update{0n,17n,G.PushRow{G.Member{0n,17n},G.RowCell{G.MaskWord{64n},
     G.RowCell{call(base,guard),G.EmptyRow{}}}}}},linking(base,guard)}} == append(base,guard) : G.Expr}:
  {==}

def appended(+base: Nat, +guard: Bool, +policy: S.Policy, +r: S.Value, +x: S.Value, +env: G.Env) ->
  {G.execute(append(base,guard),G.Bind{12n,x,G.Bind{0n,r,env}},policy) == I.added(guard,policy,r) : S.Value}:
  +last : G.Env = G.Bind{12n,x,G.Bind{0n,r,env}}
  %append_code(base,guard) : {G.execute(_,last,policy) == I.added(guard,policy,r) : S.Value}
  %split(call(base,guard),linking(base,guard),policy,r,last,{==}) : {_ == I.added(guard,policy,r) : S.Value}
  %joined(guard,policy,r) : {S.bind(S.member(r,18n),+i => S.chain(pushing(r,G.execute(call(base,guard),G.Bind{13n,i,last},policy)),
      +s => G.execute(linking(base,guard),G.Bind{0n,s,G.Bind{13n,i,last}},policy))) == _ : S.Value}
  named(S.member(r,18n),
    +i => S.chain(pushing(r,G.execute(call(base,guard),G.Bind{13n,i,last},policy)),+s => G.execute(linking(base,guard),G.Bind{0n,s,G.Bind{13n,i,last}},policy)),
    +i => S.chain(pushing(r,I.hash(policy,r,i)),+s => added(guard,policy,s,i)),
    +i =>
      %row(base,guard,policy,G.Bind{13n,S.Good{i},last}) :
        {S.chain(pushing(r,G.execute(call(base,guard),G.Bind{13n,S.Good{i},last},policy)),+s => G.execute(linking(base,guard),G.Bind{0n,s,G.Bind{13n,S.Good{i},last}},policy)) ==
         S.chain(pushing(r,_),+s => added(guard,policy,s,S.Good{i})) : S.Value}
      I.chained(pushing(r,G.execute(call(base,guard),G.Bind{13n,S.Good{i},last},policy)),
        +s => G.execute(linking(base,guard),G.Bind{0n,s,G.Bind{13n,S.Good{i},last}},policy),+s => added(guard,policy,s,S.Good{i}),
        +a => counted(base,guard,policy,G.Bind{0n,S.Good{a},G.Bind{13n,S.Good{i},last}})))

def tail(+base: Nat, +guard: Bool, n: Nat) -> G.Expr:
  G.passes(n,0n,3n,G.Binary{S.SignedLt{},G.Name{3n},G.Name{4n}},relink(base,guard),later(3n))

def relinks(+base: Nat, +guard: Bool, n: Nat, +policy: S.Policy, +env: G.Env) ->
  {G.execute(tail(base,guard,n),env,policy) == I.relinks(guard,n,policy,G.lookup(env,0n),G.lookup(env,3n),G.lookup(env,4n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      +r = G.lookup(env,0n)
      +i = G.lookup(env,3n)
      +j = I.next(policy,i)
      +limit = G.lookup(env,4n)
      %Equal.sym(S.Value,G.execute(relink(base,guard),env,policy),I.link(guard,policy,r,i),relinked(base,guard,policy,env)) :
        {S.choose(S.binary(S.SignedLt{},policy,i,limit),
           S.chain(_, +s => S.bind(j, +v => G.execute(tail(base,guard,n),G.Bind{3n,v,G.Bind{0n,s,env}},policy))),r) ==
         I.relinks(guard,1n+n,policy,r,i,limit) : S.Value}
      I.step(S.binary(S.SignedLt{},policy,i,limit),I.link(guard,policy,r,i),r,
        +s => S.bind(j, +v => G.execute(tail(base,guard,n),G.Bind{3n,v,G.Bind{0n,s,env}},policy)),
        +s => S.bind(j, +v => I.relinks(guard,n,policy,s,v,limit)),
        +a => I.bound(j,+v => G.execute(tail(base,guard,n),G.Bind{3n,v,G.Bind{0n,S.Good{a},env}},policy),
          +v => I.relinks(guard,n,policy,S.Good{a},v,limit),relinks(base,guard,n,policy,G.Bind{3n,j,G.Bind{0n,S.Good{a},env}})))

def rest(+base: Nat, +guard: Bool, n: Nat) -> G.Expr:
  G.passes(n,0n,12n,short(),append(base,guard),G.Name{12n})

def adds(+base: Nat, +guard: Bool, n: Nat, +policy: S.Policy, +r: S.Value, +x: S.Atom, +env: G.Env) ->
  {G.execute(rest(base,guard,n),G.Bind{12n,S.Good{x},G.Bind{0n,r,env}},policy) == I.adds(guard,n,policy,r) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      +last : G.Env = G.Bind{12n,S.Good{x},G.Bind{0n,r,env}}
      +test = S.binary(S.SignedLt{},policy,S.member(r,18n),S.length(S.member(r,5n)))
      %Equal.sym(S.Value,G.execute(append(base,guard),last,policy),I.added(guard,policy,r),appended(base,guard,policy,r,S.Good{x},env)) :
        {S.choose(test,S.chain(_, +s => G.execute(rest(base,guard,n),G.Bind{12n,S.Good{x},G.Bind{0n,s,last}},policy)),r) == I.adds(guard,1n+n,policy,r) : S.Value}
      I.step(test,I.added(guard,policy,r),r,
        +s => G.execute(rest(base,guard,n),G.Bind{12n,S.Good{x},G.Bind{0n,s,last}},policy),
        +s => I.adds(guard,n,policy,s),+a => adds(base,guard,n,policy,S.Good{a},x,last))

def refill(+base: Nat, +guard: Bool, n: Nat) -> G.Expr:
  G.Let{0n,G.Share{G.Update{0n,16n,G.Clear{G.Member{0n,16n}}}},
  G.Let{0n,G.Share{G.Update{0n,16n,G.Resize{G.Member{0n,16n},G.Pair{G.Name{1n},G.RowCell{G.MaskWord{64n},G.RowCell{G.MaskWord{64n},G.EmptyRow{}}}}}}},
  G.Let{3n,G.Integer{0n},G.Let{4n,G.Member{0n,18n},tail(base,guard,n)}}}}

def filling(+base: Nat, +guard: Bool, +n: Nat, +policy: S.Policy, +size: S.Atom, +env: G.Env) ->
  {G.execute(refill(base,guard,n),G.Bind{1n,S.Good{size},env},policy) == I.filling(guard,n,policy,G.lookup(env,0n),S.Good{size}) : S.Value}:
  +r = G.lookup(env,0n)
  +one : G.Env = G.Bind{1n,S.Good{size},env}
  I.chained(I.cleared(r),
    +r => S.chain(I.refilled(r,S.Good{size}), +s => S.bind(S.member(s,18n), +limit =>
      G.execute(tail(base,guard,n),G.Bind{4n,limit,G.Bind{3n,S.word(0n),G.Bind{0n,s,G.Bind{0n,r,one}}}},policy))),
    +r => S.chain(I.refilled(r,S.Good{size}), +r => S.bind(S.member(r,18n), +limit => I.relinks(guard,n,policy,r,S.word(0n),limit))),
    +a =>
      I.chained(I.refilled(S.Good{a},S.Good{size}),
        +s => S.bind(S.member(s,18n), +limit =>
          G.execute(tail(base,guard,n),G.Bind{4n,limit,G.Bind{3n,S.word(0n),G.Bind{0n,s,G.Bind{0n,S.Good{a},one}}}},policy)),
        +r => S.bind(S.member(r,18n), +limit => I.relinks(guard,n,policy,r,S.word(0n),limit)),
        +b => I.bound(S.member(S.Good{b},18n),
          +limit => G.execute(tail(base,guard,n),G.Bind{4n,limit,G.Bind{3n,S.word(0n),G.Bind{0n,S.Good{b},G.Bind{0n,S.Good{a},one}}}},policy),
          +limit => I.relinks(guard,n,policy,S.Good{b},S.word(0n),limit),
          relinks(base,guard,n,policy,G.Bind{4n,S.member(S.Good{b},18n),G.Bind{3n,S.word(0n),G.Bind{0n,S.Good{b},G.Bind{0n,S.Good{a},one}}}}))))


# A test in front of a continuation is the same as one behind it.
def moved(c: S.Value, +y: S.Value, +z: S.Value, +stay: S.Value, +x: S.Atom, -h: @+v:S.Value -> S.Value,
          again: {y == S.bind(z,h) : S.Value}, done: {stay == h(S.Good{x}) : S.Value}) ->
  {S.choose(c,y,stay) == S.bind(S.choose(c,z,S.Good{x}),h) : S.Value}:
  match c:
    case S.Fault{}: {==}
    case S.Good{S.Bit{True{}}}: again
    case S.Good{S.Bit{False{}}}: done
    case S.Good{S.Word{w}}: {==}
    case S.Good{S.Int{width,bits}}: {==}
    case S.Good{S.Float{width,bits}}: {==}
    case S.Good{S.Limit{sign,bits}}: {==}
    case S.Good{S.Power{bits}}: {==}
    case S.Good{S.Flags{xs}}: {==}
    case S.Good{S.Table{rows}}: {==}
    case S.Good{S.Row{cells}}: {==}
    case S.Good{S.PendingRow{cells}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{key,value,rest}}: {==}
    case S.Good{S.Buffer{start,xs}}: {==}
    case S.Good{S.View{i,j,d}}: {==}
    case S.Good{S.Pair{a,b}}: {==}

def stepped(w: S.Value, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, -h: @+v:S.Value -> S.Value,
            same: @+a:S.Atom -> {f(S.Good{a}) == S.bind(g(S.Good{a}),h) : S.Value}) ->
  {S.bind(w,f) == S.bind(S.chain(w,g),h) : S.Value}:
  match w:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def grow(n: Nat, +rest: G.Expr) -> G.Expr:
  G.walk(n,1n,small(),G.Boolean{False{}},G.Name{1n},twice(),rest)

def doubled(+base: Nat, +guard: Bool, k: Nat, +n: Nat, +policy: S.Policy, +size: S.Atom, +env: G.Env) ->
  {G.execute(grow(k,refill(base,guard,n)),G.Bind{1n,S.Good{size},env},policy) ==
   S.bind(I.sizes(k,policy,S.member(G.lookup(env,0n),5n),S.Good{size}), +x => I.filling(guard,n,policy,G.lookup(env,0n),x)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n++k:
      +r = G.lookup(env,0n)
      +x : S.Value = S.Good{size}
      +one : G.Env = G.Bind{1n,x,env}
      +w = S.binary(S.ShiftLeft{64n},policy,x,S.word(1n))
      moved(S.binary(S.SignedLt{},policy,x,S.binary(S.SignedMul{False{}},policy,S.word(2n),S.length(S.member(r,5n)))),
        S.bind(w, +v => G.execute(grow(k,refill(base,guard,n)),G.Bind{1n,v,one},policy)),S.chain(w, +v => I.sizes(k,policy,S.member(r,5n),v)),
        G.execute(refill(base,guard,n),one,policy),size,+v => I.filling(guard,n,policy,r,v),
        stepped(w,+v => G.execute(grow(k,refill(base,guard,n)),G.Bind{1n,v,one},policy),+v => I.sizes(k,policy,S.member(r,5n),v),
          +v => I.filling(guard,n,policy,r,v),+a => doubled(base,guard,k,n,policy,a,one)),
        filling(base,guard,n,policy,size,env))

# The captured refill still sizes its loop from the entry record.
def unsized(+base: Nat, +guard: Bool) -> G.Expr:
  G.Let{0n,G.Share{G.Update{0n,16n,G.Clear{G.Member{0n,16n}}}},
  G.Let{0n,G.Share{G.Update{0n,16n,G.Resize{G.Member{0n,16n},G.Pair{G.Name{1n},G.RowCell{G.MaskWord{64n},G.RowCell{G.MaskWord{64n},G.EmptyRow{}}}}}}},
  G.Let{3n,G.Integer{0n},G.Let{4n,G.Member{0n,18n},
    G.Passes{0n,2n,5n,3n,G.Binary{S.SignedLt{},G.Name{3n},G.Name{4n}},relink(base,guard),later(3n)}}}}}

def extent(+env: G.Env) -> Nat:
  S.visits(S.member(G.lookup(env,2n),5n))

def sized(+base: Nat, guard: Bool, +env: G.Env) -> {refill(base,guard,extent(env)) == G.unfold(15n,True{},unsized(base,guard),env) : G.Expr}:
  match guard:
    case False{}: {==}
    case True{}: {==}

# Every step of the doubling loop sizes the refill again. The entry record
# doesn't change, so each step gets the same bound.
def settled(+base: Nat, +guard: Bool, k: Nat, +env: G.Env) ->
  {grow(k,refill(base,guard,extent(env))) == G.unfold(15n,True{},grow(k,unsized(base,guard)),env) : G.Expr}:
  match k:
    case 0n: {==}
    case 1n++k:
      +next = G.extend_scope(1n,twice(),env)
      %sized(base,guard,env) : {grow(1n+k,refill(base,guard,extent(env))) ==
        G.If{small(),G.If{G.Boolean{False{}},G.Name{1n},G.Let{1n,twice(),G.unfold(15n,True{},grow(k,unsized(base,guard)),next)}},_} : G.Expr}
      %settled(base,guard,k,next) : {grow(1n+k,refill(base,guard,extent(env))) ==
        G.If{small(),G.If{G.Boolean{False{}},G.Name{1n},G.Let{1n,twice(),_}},refill(base,guard,extent(env))} : G.Expr}
      {==}

def running(+base: Nat, +guard: Bool, +loops: G.Expr, +n: Nat, +policy: S.Policy, +env: G.Env) -> S.Value:
  +r = G.lookup(env,0n)
  S.choose(S.binary(S.Eq{},policy,S.member(r,18n),S.length(S.member(r,5n))),r,
    S.chain(S.choose(S.binary(S.SignedLt{},policy,S.length(S.member(r,16n)),S.length(S.member(r,5n))),
        G.execute(loops,G.Bind{1n,S.word(1024n),env},policy),r),
      +s => G.execute(rest(base,guard,n),G.Bind{12n,S.word(0n),G.Bind{0n,s,env}},policy)))

def whole(+base: Nat, +guard: Bool, +n: Nat, +policy: S.Policy, +env: G.Env) -> S.Value:
  running(base,guard,grow(n,refill(base,guard,n)),n,policy,env)

def synced(+base: Nat, +guard: Bool, +n: Nat, +policy: S.Policy, +env: G.Env) -> {whole(base,guard,n,policy,env) == I.sync(guard,n,policy,G.lookup(env,0n)) : S.Value}:
  +r = G.lookup(env,0n)
  +same = S.binary(S.Eq{},policy,S.member(r,18n),S.length(S.member(r,5n)))
  +some = S.binary(S.SignedLt{},policy,S.length(S.member(r,16n)),S.length(S.member(r,5n)))
  %doubled(base,guard,n,n,policy,S.Word{1024n},env) :
    {whole(base,guard,n,policy,env) == S.choose(same,r,S.chain(S.choose(some,_,r), +s => I.adds(guard,n,policy,s))) : S.Value}
  %I.chained(S.choose(some,G.execute(grow(n,refill(base,guard,n)),G.Bind{1n,S.word(1024n),env},policy),r),
      +s => G.execute(rest(base,guard,n),G.Bind{12n,S.word(0n),G.Bind{0n,s,env}},policy),+s => I.adds(guard,n,policy,s),
      +a => adds(base,guard,n,policy,S.Good{a},S.Word{0n},env)) : {whole(base,guard,n,policy,env) == S.choose(same,r,_) : S.Value}
  {==}

# The captured program with or without the checks of its calls.
def program(+base: Nat, +guard: Bool) -> G.Expr:
  G.Block{G.Let{2n, G.Name{0n},
    G.If{G.Binary{S.Eq{}, G.Member{0n, 18n}, G.Length{G.Member{0n, 5n}}}, G.Name{0n},
    G.Let{0n, G.Share{G.If{G.Binary{S.SignedLt{}, G.Length{G.Member{0n, 16n}}, G.Length{G.Member{0n, 5n}}}, G.Let{1n, G.Integer{1024n}, G.Walk{2n, 5n, 1n, G.Binary{S.SignedLt{}, G.Name{1n}, G.Binary{S.SignedMul{False{}}, G.Integer{2n}, G.Length{G.Member{0n, 5n}}}}, G.Boolean{False{}}, G.Name{1n}, G.Binary{S.ShiftLeft{64n}, G.Name{1n}, G.Integer{1n}}, G.Let{0n, G.Share{G.Update{0n, 16n, G.Clear{G.Member{0n, 16n}}}}, G.Let{0n, G.Share{G.Update{0n, 16n, G.Resize{G.Member{0n, 16n}, G.Pair{G.Name{1n}, G.RowCell{G.MaskWord{64n}, G.RowCell{G.MaskWord{64n}, G.EmptyRow{}}}}}}}, G.Let{3n, G.Integer{0n}, G.Let{4n, G.Member{0n, 18n}, G.Passes{0n, 2n, 5n, 3n, G.Binary{S.SignedLt{}, G.Name{3n}, G.Name{4n}}, G.Call{1n+base, G.Let{5n, G.Name{0n}, G.Let{6n, G.Name{3n}, body(guard)}}}, G.Compute{S.Plus{}, False{}, G.Name{3n}, G.Integer{1n}}}}}}}}}, G.Name{0n}}},
    G.Let{12n, G.Integer{0n}, G.Passes{0n, 2n, 5n, 12n, G.Binary{S.SignedLt{}, G.Member{0n, 18n}, G.Length{G.Member{0n, 5n}}}, G.Let{13n, G.Member{0n, 18n}, G.Let{0n, G.Share{G.Update{0n, 17n, G.PushRow{G.Member{0n, 17n}, G.RowCell{G.MaskWord{64n}, G.RowCell{G.Call{2n+base, G.Let{14n, G.Name{0n}, G.Let{15n, G.Name{13n}, known(base,guard)}}}, G.EmptyRow{}}}}}}, G.Let{0n, G.Share{G.Call{1n+base, G.Let{5n, G.Name{0n}, G.Let{6n, G.Name{13n}, body(guard)}}}}, G.Update{0n, 18n, G.Compute{S.Plus{}, False{}, G.Member{0n, 18n}, G.Integer{1n}}}}}}, G.Name{12n}}}}}}}

def entered(+outer: G.Env, +r: S.Atom) -> G.Env:
  G.Bind{2n,S.Good{r},G.Bind{0n,S.Good{r},outer}}

def fitted(+outer: G.Env, +base: Nat, +guard: Bool, +r: S.Atom, +policy: S.Policy) ->
  {running(base,guard,G.unfold(15n,True{},grow(S.visits(S.member(S.Good{r},5n)),unsized(base,guard)),G.Bind{1n,S.word(1024n),entered(outer,r)}),
     S.visits(S.member(S.Good{r},5n)),policy,entered(outer,r)) == I.whole(guard,policy,S.Good{r}) : S.Value}:
  +n = S.visits(S.member(S.Good{r},5n))
  %settled(base,guard,n,G.Bind{1n,S.word(1024n),entered(outer,r)}) : {running(base,guard,_,n,policy,entered(outer,r)) == I.whole(guard,policy,S.Good{r}) : S.Value}
  synced(base,guard,n,policy,entered(outer,r))

def captured(+outer: G.Env, +base: Nat, guard: Bool, +r: S.Atom, +policy: S.Policy) ->
  {G.eval(program(base,guard),G.Bind{0n,S.Good{r},outer},policy) == I.whole(guard,policy,S.Good{r}) : S.Value}:
  match guard:
    case False{}: fitted(outer,base,False{},r,policy)
    case True{}: fitted(outer,base,True{},r,policy)

# The body in the frame of a call, sized and run in the caller's scope.
def frame(+base: Nat, +guard: Bool) -> G.Expr:
  G.Let{0n,G.Name{0n},program(base,guard)}

def called(+env: G.Env, +base: Nat, guard: Bool, +r: S.Atom, +policy: S.Policy, same: {S.Good{r} == G.lookup(env,0n) : S.Value}) ->
  {G.execute(G.unfold(16n,False{},frame(base,guard),env),env,policy) == I.whole(guard,policy,S.Good{r}) : S.Value}:
  match guard:
    case False{}:
      %same : {S.bind(_,+v => G.execute(G.unfold(16n,False{},program(base,False{}),G.Bind{0n,_,env}),G.Bind{0n,v,env},policy)) ==
        I.whole(False{},policy,S.Good{r}) : S.Value}
      captured(env,base,False{},r,policy)
    case True{}:
      %same : {S.bind(_,+v => G.execute(G.unfold(16n,False{},program(base,True{}),G.Bind{0n,_,env}),G.Bind{0n,v,env},policy)) ==
        I.whole(True{},policy,S.Good{r}) : S.Value}
      captured(env,base,True{},r,policy)

# What the update asks of the record, as its caller checks it.
def rule() -> G.Expr:
  G.Binary{S.Or{},G.Binary{S.Eq{},G.Member{0n,18n},G.Length{G.Member{0n,5n}}},
    G.Binary{S.And{},G.Binary{S.Eq{},G.Length{G.Member{0n,17n}},G.Member{0n,18n}},
      G.Binary{S.And{},G.Binary{S.Lt{},G.Member{0n,18n},G.Length{G.Member{0n,5n}}},
        G.Binary{S.And{},G.Binary{S.Eq{},G.SignedShr{G.Length{G.Member{0n,5n}},G.Integer{30n}},G.Integer{0n}},
          G.Binary{S.Or{},G.Binary{S.SignedLt{},G.Length{G.Member{0n,16n}},G.Length{G.Member{0n,5n}}},G.Below{0n,16n,1n,False{},G.Member{0n,18n}}}}}}}

def asked(+r: S.Value, +policy: S.Policy) -> S.Value:
  G.execute(rule(),G.Bind{0n,r,G.EmptyEnv{}},policy)

def checked(+base: Nat, guard: Bool) -> G.Expr:
  match guard:
    case False{}: program(base,False{})
    case True{}: G.If{rule(),program(base,True{}),G.Abort{}}

def updated(guard: Bool, +policy: S.Policy, +r: S.Value) -> S.Value:
  match guard:
    case False{}: I.whole(False{},policy,r)
    case True{}: S.choose(asked(r,policy),I.whole(True{},policy,r),S.Fault{})

def entry(+base: Nat, guard: Bool) -> G.Expr:
  G.Let{0n,G.Name{0n},checked(base,guard)}

def checking(+env: G.Env, +base: Nat, +r: S.Atom, +policy: S.Policy) ->
  {S.choose(asked(S.Good{r},policy),G.eval(program(base,True{}),G.Bind{0n,S.Good{r},env},policy),S.Fault{}) ==
   S.bind(S.Good{r},+v => G.execute(G.unfold(16n,False{},checked(base,True{}),G.Bind{0n,S.Good{r},env}),G.Bind{0n,v,env},policy)) : S.Value}:
  {==}

def entered_by(+env: G.Env, +base: Nat, guard: Bool, +r: S.Atom, +policy: S.Policy, same: {S.Good{r} == G.lookup(env,0n) : S.Value}) ->
  {G.execute(G.unfold(16n,False{},entry(base,guard),env),env,policy) == updated(guard,policy,S.Good{r}) : S.Value}:
  match guard:
    case False{}: called(env,base,False{},r,policy,same)
    case True{}:
      %same : {S.bind(_,+v => G.execute(G.unfold(16n,False{},checked(base,True{}),G.Bind{0n,_,env}),G.Bind{0n,v,env},policy)) ==
        updated(True{},policy,S.Good{r}) : S.Value}
      %checking(env,base,r,policy) : {_ == updated(True{},policy,S.Good{r}) : S.Value}
      %Equal.sym(S.Value,G.eval(program(base,True{}),G.Bind{0n,S.Good{r},env},policy),I.whole(True{},policy,S.Good{r}),captured(env,base,True{},r,policy)) :
        {S.choose(asked(S.Good{r},policy),_,S.Fault{}) == updated(True{},policy,S.Good{r}) : S.Value}
      {==}
