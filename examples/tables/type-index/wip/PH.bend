import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TypeIndex.bend as I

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
  {G.execute(C.body3(),G.Bind{21n,d,G.Bind{20n,f,G.Bind{19n,c,G.Bind{18n,e,G.Bind{17n,k,env}}}}},policy) == I.identity(policy,k,e,c,f,d) : S.Value}:
  match d:
    case S.Fault{}: {==}
    case S.Good{+raw}:
      named(S.choose(S.binary(S.Eq{},policy,k,S.word(5n)),S.boundary(True{},0n),S.Good{raw}),+v => G.execute(mix(17n,mix(18n,mix(19n,mix(20n,mix(23n,last()))))),G.Bind{23n,v,G.Bind{23n,S.Good{raw},G.Bind{22n,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),G.Bind{21n,S.Good{raw},G.Bind{20n,f,G.Bind{19n,c,G.Bind{18n,e,G.Bind{17n,k,env}}}}}}}},policy),
        +d => round(policy,S.magnitude([3n,7n,116n,28n,7n,118n,67n,50n,20n]),k,+h => round(policy,h,e,+h => round(policy,h,c,+h => round(policy,h,f,+h => round(policy,h,d,+h => folded(policy,h)))))),
        +d => rounds(policy,k,e,c,f,raw,d,env))

def call() -> G.Expr:
  G.Call{2n,G.Let{14n,G.Name{0n},G.Let{15n,G.Name{13n},C.body2()}}}

def given(rest: G.Expr) -> G.Expr:
  G.Call{2n,G.Let{14n,G.Name{0n},G.Let{15n,G.Name{13n},G.Block{G.Let{16n,G.Index{G.Member{14n,5n},G.Name{15n}},
    G.Return{G.Call{3n,G.Let{17n,G.Member{16n,0n},G.Let{18n,G.Member{16n,1n},G.Let{19n,G.Member{16n,2n},G.Let{20n,G.Member{16n,5n},G.Let{21n,G.Member{16n,3n},rest}}}}}}}}}}}}

def read(+r: S.Value, +i: S.Value, +t: S.Value, v: S.Value) -> S.Value:
  S.seq(r,S.seq(i,S.seq(t,S.seq(S.member(t,0n),S.seq(S.member(t,1n),S.seq(S.member(t,2n),S.seq(S.member(t,5n),S.seq(S.member(t,3n),v))))))))

def opened(+rest: G.Expr, +policy: S.Policy, +env: G.Env) ->
  {read(G.lookup(env,0n),G.lookup(env,13n),S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),
     G.execute(rest,G.Bind{21n,S.member(S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),3n),G.Bind{20n,S.member(S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),5n),G.Bind{19n,S.member(S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),2n),G.Bind{18n,S.member(S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),1n),G.Bind{17n,S.member(S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),0n),G.Bind{16n,S.apply(~S.index,S.member(G.lookup(env,0n),5n),G.lookup(env,13n)),G.Bind{15n,G.lookup(env,13n),G.Bind{14n,G.lookup(env,0n),env}}}}}}}},policy)) == G.execute(given(rest),env,policy) : S.Value}:
  {==}

def closed(+policy: S.Policy, +r: S.Value, +i: S.Value) ->
  {read(r,i,S.apply(~S.index,S.member(r,5n),i),I.identity(policy,S.member(S.apply(~S.index,S.member(r,5n),i),0n),S.member(S.apply(~S.index,S.member(r,5n),i),1n),S.member(S.apply(~S.index,S.member(r,5n),i),2n),S.member(S.apply(~S.index,S.member(r,5n),i),5n),S.member(S.apply(~S.index,S.member(r,5n),i),3n))) == I.hash(policy,r,i) : S.Value}:
  {==}

def row(+policy: S.Policy, +env: G.Env) ->
  {G.execute(call(),env,policy) == I.hash(policy,G.lookup(env,0n),G.lookup(env,13n)) : S.Value}:
  +r = G.lookup(env,0n)
  +i = G.lookup(env,13n)
  +t = S.apply(~S.index,S.member(r,5n),i)
  %opened(C.body3(),policy,env) : {_ == I.hash(policy,r,i) : S.Value}
  %closed(policy,r,i) : {read(r,i,t,G.execute(C.body3(),G.Bind{21n,S.member(t,3n),G.Bind{20n,S.member(t,5n),G.Bind{19n,S.member(t,2n),G.Bind{18n,S.member(t,1n),G.Bind{17n,S.member(t,0n),G.Bind{16n,t,G.Bind{15n,i,G.Bind{14n,r,env}}}}}}}},policy)) == _ : S.Value}
  %hashed(policy,S.member(t,0n),S.member(t,1n),S.member(t,2n),S.member(t,5n),S.member(t,3n),G.Bind{16n,t,G.Bind{15n,i,G.Bind{14n,r,env}}}) :
    {read(r,i,t,G.execute(C.body3(),G.Bind{21n,S.member(t,3n),G.Bind{20n,S.member(t,5n),G.Bind{19n,S.member(t,2n),G.Bind{18n,S.member(t,1n),G.Bind{17n,S.member(t,0n),G.Bind{16n,t,G.Bind{15n,i,G.Bind{14n,r,env}}}}}}}},policy)) == read(r,i,t,_) : S.Value}
  {==}
