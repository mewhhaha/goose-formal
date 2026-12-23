import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./EffectSpec.bend as E
import ./DeferSpec.bend as Q
import ./DeferModel.bend as V

# The captured source computes the walk of DeferModel for every
# environment that holds the two records.
def owner_test() -> G.Expr:
  G.Binary{S.Or{},G.Binary{S.Ne{},G.Widen32{G.Column{G.Member{0n,4n},G.Pair{G.Name{4n},G.Integer{2n}}}},G.Constant{1n,43n}},
    G.Binary{S.SignedLt32{},G.Column{G.Member{0n,4n},G.Pair{G.Name{4n},G.Integer{11n}}},G.Integer{0n}}}

def owner_at(child: G.Expr) -> G.Expr:
  G.If{G.Binary{S.SignedGe{},G.Name{4n},G.Integer{0n}},G.If{G.Binary{S.Eq{},G.Member{3n,2n},G.Name{4n}},G.Boolean{True{}},
    G.If{owner_test(),G.Boolean{False{}},G.Let{4n,G.Column{G.Member{0n,11n},G.Pair{G.Widen32{G.Column{G.Member{0n,4n},G.Pair{G.Name{4n},G.Integer{11n}}}},G.Integer{7n}}},child}}},
    G.Boolean{False{}}}

def entry_two(walk: G.Expr, one: G.Expr, two: G.Expr) -> G.Expr:
  G.If{G.Binary{S.SignedGe{},G.Name{2n},G.Integer{0n}},G.Let{3n,G.Index{G.Member{1n,54n},G.Name{2n}},G.Let{2n,G.Compute{S.Minus{},False{},G.Name{2n},G.Integer{1n}},
    G.If{G.Binary{S.Ne{},G.Widen32{G.Column{G.Member{0n,4n},G.Pair{G.Member{3n,0n},G.Integer{2n}}}},G.Constant{0n,59n}},one,
      G.Let{5n,G.Let{4n,G.Member{1n,70n},walk},G.If{G.Name{5n},G.Block{G.Return{G.Boolean{True{}}}},two}}}}},G.Return{G.Boolean{False{}}}}

def entry_at(walk: G.Expr, +child: G.Expr) -> G.Expr:
  entry_two(walk,child,child)

def program(walk: G.Expr) -> G.Expr:
  G.Block{G.Let{2n,G.Compute{S.Minus{},False{},G.Member{1n,106n},G.Integer{1n}},walk}}

def owner() -> G.Expr:
  owner_at(G.Recur{})

def loop() -> G.Expr:
  entry_at(G.Ranked{0n,4n,4n,owner()},G.Recur{})

def whole() -> {program(G.Ranked{1n,54n,54n,loop()}) == C.tree() : G.Expr}:
  {==}

# Every visit of both loops, written out.
def owners(k: Nat) -> G.Expr:
  match k:
    case 0n: G.Abort{}
    case 1n+j: G.Block{owner_at(owners(j))}

def entries(k: Nat, +m: Nat) -> G.Expr:
  match k:
    case 0n: G.Abort{}
    case 1n+j: G.Block{entry_at(owners(m),entries(j,m))}

def inner(k: Nat, +links: Nat) -> {G.descend(k,links,owner()) == owners(k) : G.Expr}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      %inner(j,links) : {G.descend(1n+j,links,owner()) == G.Block{owner_at(_)} : G.Expr}
      {==}

# The scopes in which the parts of a visit are expanded and run.
def row(+env: G.Env) -> S.Value:
  S.apply(~S.index,S.member(G.lookup(env,1n),54n),G.lookup(env,2n))

def moved(+env: G.Env, +p: S.Policy) -> G.Env:
  G.Bind{2n,V.down(p,G.lookup(env,2n)),G.Bind{3n,row(env),env}}

def asked(+env: G.Env, +p: S.Policy) -> G.Env:
  G.Bind{4n,S.member(G.lookup(env,1n),70n),moved(env,p)}

def answered(+walk: G.Expr, +env: G.Env, +p: S.Policy) -> G.Env:
  G.Bind{5n,S.seq(S.member(G.lookup(env,1n),70n),G.execute(walk,asked(env,p),p)),moved(env,p)}

def opened(+env: G.Env, +child: G.Expr, +links: Nat, +m: Nat, same: {S.visits(S.member(G.lookup(env,0n),4n)) == m : Nat}) ->
  {G.unfold(15n,True{},G.Block{G.plug(loop(),links,child)},env) ==
   G.Block{entry_two(G.descend(m,m,owner()),G.unfold(15n,True{},child,moved(env,S.Modulo{0n})),
     G.unfold(15n,True{},child,answered(G.descend(m,m,owner()),env,S.Modulo{0n})))} : G.Expr}:
  %same : {G.unfold(15n,True{},G.Block{G.plug(loop(),links,child)},env) ==
   G.Block{entry_two(G.descend(_,_,owner()),G.unfold(15n,True{},child,moved(env,S.Modulo{0n})),
     G.unfold(15n,True{},child,answered(G.descend(_,_,owner()),env,S.Modulo{0n})))} : G.Expr}
  {==}

def outer(k: Nat, +links: Nat, +env: G.Env, +m: Nat, +same: {S.visits(S.member(G.lookup(env,0n),4n)) == m : Nat}) ->
  {G.unfold(15n,True{},G.descend(k,links,loop()),env) == entries(k,m) : G.Expr}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +child = G.descend(j,links,loop())
      +walk = G.descend(m,m,owner())
      +whole = G.unfold(15n,True{},G.descend(1n+j,links,loop()),env)
      +one = moved(env,S.Modulo{0n})
      +two = answered(walk,env,S.Modulo{0n})
      %outer(j,links,one,m,same) : {whole == G.Block{entry_two(owners(m),_,entries(j,m))} : G.Expr}
      %outer(j,links,two,m,same) : {whole == G.Block{entry_two(owners(m),G.unfold(15n,True{},child,one),_)} : G.Expr}
      %inner(m,m) : {whole == G.Block{entry_two(_,G.unfold(15n,True{},child,one),G.unfold(15n,True{},child,two))} : G.Expr}
      opened(env,child,links,m,same)

# One step outwards, with the rest of the walk as a value.
def climbed(+env: G.Env) -> S.Value:
  S.apply(~S.column,S.member(G.lookup(env,0n),11n),S.apply(~S.pair,S.widen32(S.apply(~S.column,S.member(G.lookup(env,0n),4n),S.apply(~S.pair,G.lookup(env,4n),S.word(11n)))),S.word(7n)))

def owner_shown(+env: G.Env, rest: S.Value) -> S.Value:
  +nodes = S.member(G.lookup(env,0n),4n)
  +at = G.lookup(env,4n)
  S.choose(S.binary(S.SignedGe{},S.Exact{},at,S.word(0n)),S.choose(S.binary(S.Eq{},S.Exact{},S.member(G.lookup(env,3n),2n),at),S.bit(True{}),
    S.choose(S.binary(S.Or{},S.Exact{},S.binary(S.Ne{},S.Exact{},S.widen32(S.apply(~S.column,nodes,S.apply(~S.pair,at,S.word(2n)))),S.word(43n)),
      S.binary(S.SignedLt32{},S.Exact{},S.apply(~S.column,nodes,S.apply(~S.pair,at,S.word(11n))),S.word(0n))),S.bit(False{}),S.seq(climbed(env),rest))),S.bit(False{}))

def owner_run(+child: G.Expr, +env: G.Env, p: S.Policy) ->
  {G.execute(G.Block{owner_at(child)},env,p) == owner_shown(env,G.execute(child,G.Bind{4n,climbed(env),env},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def owner_source(k: Nat, +env: G.Env, +p: S.Policy, +v2: S.Value, +v4: S.Value) ->
  {G.execute(owners(k),env,p) == M.inner(k,G.lookup(env,0n),G.lookup(env,1n),v2,G.lookup(env,3n),v4,G.lookup(env,4n)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      %owner_source(j,G.Bind{4n,climbed(env),env},p,v2,v4) : {G.execute(owners(1n+j),env,p) == owner_shown(env,_) : S.Value}
      owner_run(owners(j),env,p)

# One entry of the loop stack, with both ways on as values.
def entry_shown(+env: G.Env, +p: S.Policy, reply: S.Value, one: S.Value, two: S.Value) -> S.Value:
  +whole = S.seq(S.member(G.lookup(env,1n),70n),reply)
  S.choose(S.binary(S.SignedGe{},S.Exact{},G.lookup(env,2n),S.word(0n)),S.seq(row(env),S.seq(V.down(p,G.lookup(env,2n)),S.choose(S.binary(S.Ne{},S.Exact{},
    S.widen32(S.apply(~S.column,S.member(G.lookup(env,0n),4n),S.apply(~S.pair,S.member(row(env),0n),S.word(2n)))),S.word(59n)),one,
    S.seq(whole,S.choose(whole,S.bit(True{}),two))))),S.bit(False{}))

def entry_run(+walk: G.Expr, +child: G.Expr, +env: G.Env, p: S.Policy) ->
  {G.execute(G.Block{entry_at(walk,child)},env,p) == entry_shown(env,p,G.execute(walk,asked(env,p),p),G.execute(child,moved(env,p),p),G.execute(child,answered(walk,env,p),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def entry_source(k: Nat, +env: G.Env, +p: S.Policy, +m: Nat, +same: {S.visits(S.member(G.lookup(env,0n),4n)) == m : Nat}) ->
  {G.execute(entries(k,m),env,p) == V.outer(k,p,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +v0 = G.lookup(env,0n)
      +v1 = G.lookup(env,1n)
      +v2 = G.lookup(env,2n)
      +child = entries(j,m)
      +to = V.down(p,v2)
      +rest = V.outer(j,p,v0,v1,to)
      +whole = G.execute(entries(1n+j,m),env,p)
      +one = moved(env,p)
      +two = answered(owners(m),env,p)
      %Equal.sym(Nat,S.visits(S.member(v0,4n)),m,same) : {whole == entry_shown(env,p,M.inner(_,v0,v1,v2,row(env),to,S.member(v1,70n)),rest,rest) : S.Value}
      %owner_source(m,asked(env,p),p,v2,to) : {whole == entry_shown(env,p,_,rest,rest) : S.Value}
      %entry_source(j,one,p,m,same) : {whole == entry_shown(env,p,G.execute(owners(m),asked(env,p),p),_,rest) : S.Value}
      %entry_source(j,two,p,m,same) : {whole == entry_shown(env,p,G.execute(owners(m),asked(env,p),p),G.execute(child,one,p),_) : S.Value}
      entry_run(owners(m),child,env,p)

def entered(+env: G.Env, +p: S.Policy) -> G.Env:
  G.Bind{2n,V.down(p,S.member(G.lookup(env,1n),106n)),env}

def expanded(+env: G.Env, +k: Nat, +m: Nat, rows: {S.visits(S.member(G.lookup(env,1n),54n)) == k : Nat}, +same: {S.visits(S.member(G.lookup(env,0n),4n)) == m : Nat}) ->
  {G.prepare(C.tree(),env) == program(entries(k,m)) : G.Expr}:
  +to = entered(env,S.Modulo{0n})
  %outer(k,k,to,m,same) : {G.prepare(C.tree(),env) == program(_) : G.Expr}
  %rows : {G.prepare(C.tree(),env) == program(G.unfold(15n,True{},G.descend(_,_,loop()),to)) : G.Expr}
  {==}

def program_run(+walk: G.Expr, +env: G.Env, p: S.Policy) ->
  {G.execute(program(walk),env,p) == S.seq(V.down(p,S.member(G.lookup(env,1n),106n)),G.execute(walk,entered(env,p),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def evaluated(+env: G.Env, +p: S.Policy, +k: Nat, +m: Nat, rows: {S.visits(S.member(G.lookup(env,1n),54n)) == k : Nat}, +same: {S.visits(S.member(G.lookup(env,0n),4n)) == m : Nat}) ->
  {G.eval(C.tree(),env,p) == S.seq(V.down(p,S.member(G.lookup(env,1n),106n)),V.outer(k,p,G.lookup(env,0n),G.lookup(env,1n),V.down(p,S.member(G.lookup(env,1n),106n)))) : S.Value}:
  +i = V.down(p,S.member(G.lookup(env,1n),106n))
  +code = program(entries(k,m))
  %entry_source(k,entered(env,p),p,m,same) : {G.eval(C.tree(),env,p) == S.seq(i,_) : S.Value}
  %program_run(entries(k,m),env,p) : {G.eval(C.tree(),env,p) == _ : S.Value}
  %expanded(env,k,m,rows,same) : {G.eval(C.tree(),env,p) == G.execute(_,env,p) : S.Value}
  {==}

def source(+nodes: List<&2,List<&2,Nat>>, +symbols: List<&2,List<&2,Nat>>, +stack: List<&2,List<&2,Nat>>, +start: Nat, +count: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(nodes,symbols,stack,start,count),p) == E.value(Q.result(p,nodes,symbols,stack,start,count)) : S.Value}:
  +env = C.inputs(nodes,symbols,stack,start,count)
  %V.result(p,nodes,symbols,stack,start,count) : {G.eval(C.tree(),env,p) == _ : S.Value}
  evaluated(env,p,1n+S.rows(stack),1n+S.rows(nodes),{==},{==})
