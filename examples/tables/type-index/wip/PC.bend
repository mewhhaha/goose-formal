import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./TypeIndex.bend as I
import ./PH.bend as H
import ./RowPush.bend as P

def small() -> G.Expr:
  G.Binary{S.SignedLt{},G.Name{1n},G.Binary{S.SignedMul{False{}},G.Integer{2n},G.Length{G.Member{0n,5n}}}}

def twice() -> G.Expr:
  G.Binary{S.ShiftLeft{64n},G.Name{1n},G.Integer{1n}}

def relink() -> G.Expr:
  G.Call{1n,G.Let{5n,G.Name{0n},G.Let{6n,G.Name{3n},C.body1()}}}

def later(slot: Nat) -> G.Expr:
  G.Compute{S.Plus{},False{},G.Name{slot},G.Integer{1n}}

def append() -> G.Expr:
  G.Let{13n,G.Member{0n,18n},G.Let{0n,G.Share{G.Update{0n,17n,G.PushRow{G.Member{0n,17n},G.RowCell{G.MaskWord{64n},
    G.RowCell{G.Call{2n,G.Let{14n,G.Name{0n},G.Let{15n,G.Name{13n},C.body2()}}},G.EmptyRow{}}}}}},
  G.Let{0n,G.Share{G.Call{1n,G.Let{5n,G.Name{0n},G.Let{6n,G.Name{13n},C.body1()}}}},
    G.Update{0n,18n,G.Compute{S.Plus{},False{},G.Member{0n,18n},G.Integer{1n}}}}}}

def short() -> G.Expr:
  G.Binary{S.SignedLt{},G.Member{0n,18n},G.Length{G.Member{0n,5n}}}

# Every step only reads the record and its own index.
def relinked(policy: S.Policy, +env: G.Env) ->
  {G.execute(relink(),env,policy) == I.link(policy,G.lookup(env,0n),G.lookup(env,3n)) : S.Value}:
  match policy:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def linking() -> G.Expr:
  G.Let{0n,G.Share{G.Call{1n,G.Let{5n,G.Name{0n},G.Let{6n,G.Name{13n},C.body1()}}}},
    G.Update{0n,18n,G.Compute{S.Plus{},False{},G.Member{0n,18n},G.Integer{1n}}}}

def counted(policy: S.Policy, +env: G.Env) ->
  {G.execute(linking(),env,policy) ==
   S.chain(I.link(policy,G.lookup(env,0n),G.lookup(env,13n)), +r => S.update(I.next(policy,S.member(r,18n)),r,18n)) : S.Value}:
  match policy:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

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

def added(+policy: S.Policy, +r: S.Value, +i: S.Value) -> S.Value:
  S.chain(I.link(policy,r,i), +r => S.update(I.next(policy,S.member(r,18n)),r,18n))

def joined(+policy: S.Policy, +r: S.Value) ->
  {S.bind(S.member(r,18n),+i => S.chain(pushing(r,I.hash(policy,r,i)),+s => added(policy,s,i))) == I.added(policy,r) : S.Value}:
  {==}

def append_code() -> {G.Let{13n,G.Member{0n,18n},G.Let{0n,G.Share{G.Update{0n,17n,G.PushRow{G.Member{0n,17n},G.RowCell{G.MaskWord{64n},
     G.RowCell{H.call(),G.EmptyRow{}}}}}},linking()}} == append() : G.Expr}:
  {==}

def appended(+policy: S.Policy, +r: S.Value, +x: S.Value, +env: G.Env) ->
  {G.execute(append(),G.Bind{12n,x,G.Bind{0n,r,env}},policy) == I.added(policy,r) : S.Value}:
  +last : G.Env = G.Bind{12n,x,G.Bind{0n,r,env}}
  %append_code() : {G.execute(_,last,policy) == I.added(policy,r) : S.Value}
  %split(H.call(),linking(),policy,r,last,{==}) : {_ == I.added(policy,r) : S.Value}
  %joined(policy,r) : {S.bind(S.member(r,18n),+i => S.chain(pushing(r,G.execute(H.call(),G.Bind{13n,i,last},policy)),
      +s => G.execute(linking(),G.Bind{0n,s,G.Bind{13n,i,last}},policy))) == _ : S.Value}
  H.named(S.member(r,18n),
    +i => S.chain(pushing(r,G.execute(H.call(),G.Bind{13n,i,last},policy)),+s => G.execute(linking(),G.Bind{0n,s,G.Bind{13n,i,last}},policy)),
    +i => S.chain(pushing(r,I.hash(policy,r,i)),+s => added(policy,s,i)),
    +i =>
      %H.row(policy,G.Bind{13n,S.Good{i},last}) :
        {S.chain(pushing(r,G.execute(H.call(),G.Bind{13n,S.Good{i},last},policy)),+s => G.execute(linking(),G.Bind{0n,s,G.Bind{13n,S.Good{i},last}},policy)) ==
         S.chain(pushing(r,_),+s => added(policy,s,S.Good{i})) : S.Value}
      I.chained(pushing(r,G.execute(H.call(),G.Bind{13n,S.Good{i},last},policy)),
        +s => G.execute(linking(),G.Bind{0n,s,G.Bind{13n,S.Good{i},last}},policy),+s => added(policy,s,S.Good{i}),
        +a => counted(policy,G.Bind{0n,S.Good{a},G.Bind{13n,S.Good{i},last}})))

def tail(n: Nat) -> G.Expr:
  G.passes(n,0n,3n,G.Binary{S.SignedLt{},G.Name{3n},G.Name{4n}},relink(),later(3n))

def relinks(n: Nat, +policy: S.Policy, +env: G.Env) ->
  {G.execute(tail(n),env,policy) == I.relinks(n,policy,G.lookup(env,0n),G.lookup(env,3n),G.lookup(env,4n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      +r = G.lookup(env,0n)
      +i = G.lookup(env,3n)
      +j = I.next(policy,i)
      +limit = G.lookup(env,4n)
      %Equal.sym(S.Value,G.execute(relink(),env,policy),I.link(policy,r,i),relinked(policy,env)) :
        {S.choose(S.binary(S.SignedLt{},policy,i,limit),
           S.chain(_, +s => S.bind(j, +v => G.execute(tail(n),G.Bind{3n,v,G.Bind{0n,s,env}},policy))),r) ==
         I.relinks(1n+n,policy,r,i,limit) : S.Value}
      I.step(S.binary(S.SignedLt{},policy,i,limit),I.link(policy,r,i),r,
        +s => S.bind(j, +v => G.execute(tail(n),G.Bind{3n,v,G.Bind{0n,s,env}},policy)),
        +s => S.bind(j, +v => I.relinks(n,policy,s,v,limit)),
        +a => I.bound(j,+v => G.execute(tail(n),G.Bind{3n,v,G.Bind{0n,S.Good{a},env}},policy),
          +v => I.relinks(n,policy,S.Good{a},v,limit),relinks(n,policy,G.Bind{3n,j,G.Bind{0n,S.Good{a},env}})))

def rest(n: Nat) -> G.Expr:
  G.passes(n,0n,12n,short(),append(),G.Name{12n})

def adds(n: Nat, +policy: S.Policy, +r: S.Value, +x: S.Atom, +env: G.Env) ->
  {G.execute(rest(n),G.Bind{12n,S.Good{x},G.Bind{0n,r,env}},policy) == I.adds(n,policy,r) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      +last : G.Env = G.Bind{12n,S.Good{x},G.Bind{0n,r,env}}
      +test = S.binary(S.SignedLt{},policy,S.member(r,18n),S.length(S.member(r,5n)))
      %Equal.sym(S.Value,G.execute(append(),last,policy),I.added(policy,r),appended(policy,r,S.Good{x},env)) :
        {S.choose(test,S.chain(_, +s => G.execute(rest(n),G.Bind{12n,S.Good{x},G.Bind{0n,s,last}},policy)),r) == I.adds(1n+n,policy,r) : S.Value}
      I.step(test,I.added(policy,r),r,
        +s => G.execute(rest(n),G.Bind{12n,S.Good{x},G.Bind{0n,s,last}},policy),
        +s => I.adds(n,policy,s),+a => adds(n,policy,S.Good{a},x,last))

def refill(n: Nat) -> G.Expr:
  G.Let{0n,G.Share{G.Update{0n,16n,G.Clear{G.Member{0n,16n}}}},
  G.Let{0n,G.Share{G.Update{0n,16n,G.Resize{G.Member{0n,16n},G.Pair{G.Name{1n},G.RowCell{G.MaskWord{64n},G.RowCell{G.MaskWord{64n},G.EmptyRow{}}}}}}},
  G.Let{3n,G.Integer{0n},G.Let{4n,G.Member{0n,18n},tail(n)}}}}

def filling(+n: Nat, +policy: S.Policy, +size: S.Atom, +env: G.Env) ->
  {G.execute(refill(n),G.Bind{1n,S.Good{size},env},policy) == I.filling(n,policy,G.lookup(env,0n),S.Good{size}) : S.Value}:
  +r = G.lookup(env,0n)
  +one : G.Env = G.Bind{1n,S.Good{size},env}
  I.chained(I.cleared(r),
    +r => S.chain(I.refilled(r,S.Good{size}), +s => S.bind(S.member(s,18n), +limit =>
      G.execute(tail(n),G.Bind{4n,limit,G.Bind{3n,S.word(0n),G.Bind{0n,s,G.Bind{0n,r,one}}}},policy))),
    +r => S.chain(I.refilled(r,S.Good{size}), +r => S.bind(S.member(r,18n), +limit => I.relinks(n,policy,r,S.word(0n),limit))),
    +a =>
      I.chained(I.refilled(S.Good{a},S.Good{size}),
        +s => S.bind(S.member(s,18n), +limit =>
          G.execute(tail(n),G.Bind{4n,limit,G.Bind{3n,S.word(0n),G.Bind{0n,s,G.Bind{0n,S.Good{a},one}}}},policy)),
        +r => S.bind(S.member(r,18n), +limit => I.relinks(n,policy,r,S.word(0n),limit)),
        +b => I.bound(S.member(S.Good{b},18n),
          +limit => G.execute(tail(n),G.Bind{4n,limit,G.Bind{3n,S.word(0n),G.Bind{0n,S.Good{b},G.Bind{0n,S.Good{a},one}}}},policy),
          +limit => I.relinks(n,policy,S.Good{b},S.word(0n),limit),
          relinks(n,policy,G.Bind{4n,S.member(S.Good{b},18n),G.Bind{3n,S.word(0n),G.Bind{0n,S.Good{b},G.Bind{0n,S.Good{a},one}}}}))))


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

def doubled(k: Nat, +n: Nat, +policy: S.Policy, +size: S.Atom, +env: G.Env) ->
  {G.execute(grow(k,refill(n)),G.Bind{1n,S.Good{size},env},policy) ==
   S.bind(I.sizes(k,policy,S.member(G.lookup(env,0n),5n),S.Good{size}), +x => I.filling(n,policy,G.lookup(env,0n),x)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n++k:
      +r = G.lookup(env,0n)
      +x : S.Value = S.Good{size}
      +one : G.Env = G.Bind{1n,x,env}
      +w = S.binary(S.ShiftLeft{64n},policy,x,S.word(1n))
      moved(S.binary(S.SignedLt{},policy,x,S.binary(S.SignedMul{False{}},policy,S.word(2n),S.length(S.member(r,5n)))),
        S.bind(w, +v => G.execute(grow(k,refill(n)),G.Bind{1n,v,one},policy)),S.chain(w, +v => I.sizes(k,policy,S.member(r,5n),v)),
        G.execute(refill(n),one,policy),size,+v => I.filling(n,policy,r,v),
        stepped(w,+v => G.execute(grow(k,refill(n)),G.Bind{1n,v,one},policy),+v => I.sizes(k,policy,S.member(r,5n),v),
          +v => I.filling(n,policy,r,v),+a => doubled(k,n,policy,a,one)),
        filling(n,policy,size,env))

def whole(+n: Nat, +policy: S.Policy, +env: G.Env) -> S.Value:
  +r = G.lookup(env,0n)
  S.choose(S.binary(S.Eq{},policy,S.member(r,18n),S.length(S.member(r,5n))),r,
    S.chain(S.choose(S.binary(S.SignedLt{},policy,S.length(S.member(r,16n)),S.length(S.member(r,5n))),
        G.execute(grow(n,refill(n)),G.Bind{1n,S.word(1024n),env},policy),r),
      +s => G.execute(rest(n),G.Bind{12n,S.word(0n),G.Bind{0n,s,env}},policy)))

def synced(+n: Nat, +policy: S.Policy, +env: G.Env) -> {whole(n,policy,env) == I.sync(n,policy,G.lookup(env,0n)) : S.Value}:
  +r = G.lookup(env,0n)
  +same = S.binary(S.Eq{},policy,S.member(r,18n),S.length(S.member(r,5n)))
  +some = S.binary(S.SignedLt{},policy,S.length(S.member(r,16n)),S.length(S.member(r,5n)))
  %doubled(n,n,policy,S.Word{1024n},env) :
    {whole(n,policy,env) == S.choose(same,r,S.chain(S.choose(some,_,r), +s => I.adds(n,policy,s))) : S.Value}
  %I.chained(S.choose(some,G.execute(grow(n,refill(n)),G.Bind{1n,S.word(1024n),env},policy),r),
      +s => G.execute(rest(n),G.Bind{12n,S.word(0n),G.Bind{0n,s,env}},policy),+s => I.adds(n,policy,s),
      +a => adds(n,policy,S.Good{a},S.Word{0n},env)) : {whole(n,policy,env) == S.choose(same,r,_) : S.Value}
  {==}

def captured(+r: S.Atom, +policy: S.Policy) ->
  {G.eval(C.tree(),G.Bind{0n,S.Good{r},G.EmptyEnv{}},policy) == I.whole(policy,S.Good{r}) : S.Value}:
  synced(S.visits(S.member(S.Good{r},5n)),policy,G.Bind{2n,S.Good{r},G.Bind{0n,S.Good{r},G.EmptyEnv{}}})

def record(+types: List<&2,List<&2,Nat>>, +buckets: List<&2,List<&2,Nat>>, +links: List<&2,List<&2,Nat>>, +count: Nat) -> S.Atom:
  I.record(types,S.Table{buckets},S.Table{links},S.Word{count})

# Replace the arguments as a whole. Evaluating the loops for a concrete
# record would expand their numerals.
def source(+types: List<&2,List<&2,Nat>>, +buckets: List<&2,List<&2,Nat>>, +links: List<&2,List<&2,Nat>>, +count: Nat, +policy: S.Policy) ->
  {G.eval(C.tree(),C.inputs(types,buckets,links,count),policy) == I.whole(policy,I.input(types,buckets,links,count)) : S.Value}:
  +r : S.Value = S.Good{record(types,buckets,links,count)}
  +env : G.Env = G.Bind{0n,r,G.EmptyEnv{}}
  +given : {env == C.inputs(types,buckets,links,count) : G.Env} = {==}
  +input : {r == I.input(types,buckets,links,count) : S.Value} = {==}
  %given : {G.eval(C.tree(),_,policy) == I.whole(policy,I.input(types,buckets,links,count)) : S.Value}
  %input : {G.eval(C.tree(),env,policy) == I.whole(policy,_) : S.Value}
  captured(record(types,buckets,links,count),policy)
