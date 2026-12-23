import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./IntervalSource.bend as Q
import ./EffectModel.bend as V
import ./Contracts.bend as K
import ./Requires.bend as Requires

# The inner walk over the cells of the frame, with the callee's body.
def inner_at(+callee: G.Expr, child: G.Expr) -> G.Expr:
  G.If{G.Binary{S.SignedGe{},G.Name{5n},G.Integer{0n}},G.Let{6n,G.Index{G.Member{0n,7n},G.Name{5n}},
    G.If{G.Binary{S.SignedGe{},G.Call{1n,G.Let{7n,G.Name{0n},G.Let{8n,G.Widen32{G.Member{6n,4n}},G.Let{9n,G.Widen32{G.Name{4n}},callee}}}},G.Integer{0n}},
      G.Boolean{True{}},G.Let{5n,G.Widen32{G.Member{6n,18n}},child}}},G.Boolean{False{}}}

# The outer walk over the alternatives of the set.
def forward(child: G.Expr) -> G.Expr:
  G.Let{3n,G.Column{G.Member{0n,6n},G.Pair{G.Widen32{G.Name{3n}},G.Integer{4n}}},child}

def outer_two(+walk: G.Expr, one: G.Expr, two: G.Expr) -> G.Expr:
  G.If{G.Binary{S.SignedGe32{},G.Name{3n},G.Integer{0n}},G.Let{4n,G.Column{G.Member{0n,6n},G.Pair{G.Widen32{G.Name{3n}},G.Integer{0n}}},
    G.If{G.Binary{S.And{},G.Binary{S.Ne{},G.Name{4n},G.Integer{0n}},G.Binary{S.Eq{},G.Widen32{G.Column{G.Member{0n,1n},G.Pair{G.Widen32{G.Name{4n}},G.Integer{1n}}}},G.Name{2n}}},
      G.Let{18n,G.Let{5n,G.Column{G.Member{0n,9n},G.Pair{G.Name{2n},G.Integer{16n}}},walk},G.If{G.Name{18n},G.Block{G.Return{G.Boolean{True{}}}},forward(one)}},forward(two)}},
    G.Return{G.Boolean{False{}}}}

def outer_at(+walk: G.Expr, +child: G.Expr) -> G.Expr:
  outer_two(walk,child,child)

def program(walk: G.Expr) -> G.Expr:
  G.Block{G.Let{3n,G.Column{G.Member{0n,5n},G.Pair{G.Name{1n},G.Integer{0n}}},walk}}

# A checked build tests the search's entry condition before its body.
def condition(rules: K.Rules) -> G.Expr:
  match rules:
    case K.CheckCall{id,test,rest}: test
    case _: G.Abort{}

def tested(guarded: Bool, body: G.Expr) -> G.Expr:
  match guarded:
    case True{}: G.If{condition(Requires.rules()),body,G.Abort{}}
    case False{}: body

def cell(+g: Bool, +n: Nat) -> G.Expr:
  inner_at(tested(g,Q.capped(n)),G.Recur{})

def alternative(+g: Bool, +n: Nat) -> G.Expr:
  outer_at(G.Ranked{0n,7n,7n,cell(g,n)},G.Recur{})

# The source, with the rounds of the callee behind a name.
def capped(+g: Bool, +n: Nat) -> G.Expr:
  program(G.Ranked{0n,6n,6n,alternative(g,n)})

def whole() -> {capped(False{},65n) == C.tree() : G.Expr}:
  {==}

# The same program with every loop expanded.
def cells(k: Nat, +g: Bool, +n: Nat) -> G.Expr:
  match k:
    case 0n: G.Abort{}
    case 1n+j: G.Block{inner_at(tested(g,Q.code(n)),cells(j,g,n))}

def alternatives(k: Nat, +g: Bool, +i: Nat, +n: Nat) -> G.Expr:
  match k:
    case 0n: G.Abort{}
    case 1n+j: G.Block{outer_at(cells(i,g,n),alternatives(j,g,i,n))}

def onward(+env: G.Env) -> G.Env:
  +row = S.apply(~S.index,S.member(G.lookup(env,0n),7n),G.lookup(env,5n))
  G.Bind{5n,S.widen32(S.member(row,18n)),G.Bind{6n,row,env}}

def inner_step(+g: Bool, +n: Nat, +child: G.Expr, +links: Nat, +env: G.Env) ->
  {G.unfold(14n,True{},G.Block{G.plug(cell(g,n),links,child)},env) == G.Block{inner_at(tested(g,Q.code(n)),G.unfold(14n,True{},child,onward(env)))} : G.Expr}:
  match g:
    case True{}: {==}
    case False{}: {==}

def inner(k: Nat, +g: Bool, +n: Nat, +links: Nat, +env: G.Env) ->
  {G.unfold(14n,True{},G.descend(k,links,cell(g,n)),env) == cells(k,g,n) : G.Expr}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      %inner(j,g,n,links,onward(env)) : {G.unfold(14n,True{},G.descend(1n+j,links,cell(g,n)),env) == G.Block{inner_at(tested(g,Q.code(n)),_)} : G.Expr}
      inner_step(g,n,G.descend(j,links,cell(g,n)),links,env)

# The scopes in which the parts of an outer visit are expanded.
def rooted(+env: G.Env) -> G.Env:
  G.Bind{4n,S.apply(~S.column,S.member(G.lookup(env,0n),6n),S.apply(~S.pair,S.widen32(G.lookup(env,3n)),S.word(0n))),env}

def first(+env: G.Env) -> S.Value:
  S.apply(~S.column,S.member(G.lookup(env,0n),9n),S.apply(~S.pair,G.lookup(env,2n),S.word(16n)))

def framed(+env: G.Env) -> G.Env:
  G.Bind{5n,first(env),rooted(env)}

def moved(+env: G.Env, +to: G.Env) -> G.Env:
  G.Bind{3n,S.apply(~S.column,S.member(G.lookup(env,0n),6n),S.apply(~S.pair,S.widen32(G.lookup(env,3n)),S.word(4n))),to}

def asked(+g: Bool, +n: Nat, +env: G.Env, +i: Nat) -> G.Env:
  G.Bind{18n,S.seq(first(env),G.execute(G.unfold(14n,True{},G.descend(i,i,cell(g,n)),framed(env)),framed(env),S.Modulo{0n})),rooted(env)}

def outer_step(+g: Bool, +n: Nat, +child: G.Expr, +links: Nat, +env: G.Env, +i: Nat, same: {S.visits(S.member(G.lookup(env,0n),7n)) == i : Nat}) ->
  {G.unfold(15n,True{},G.Block{G.plug(alternative(g,n),links,child)},env) ==
   G.Block{outer_two(G.unfold(14n,True{},G.descend(i,i,cell(g,n)),framed(env)),G.unfold(15n,True{},child,moved(env,asked(g,n,env,i))),
     G.unfold(15n,True{},child,moved(env,rooted(env))))} : G.Expr}:
  match g:
    case True{}:
      %same : {G.unfold(15n,True{},G.Block{G.plug(alternative(True{},n),links,child)},env) ==
       G.Block{outer_two(G.unfold(14n,True{},G.descend(_,_,cell(True{},n)),framed(env)),G.unfold(15n,True{},child,moved(env,asked(True{},n,env,_))),
         G.unfold(15n,True{},child,moved(env,rooted(env))))} : G.Expr}
      {==}
    case False{}:
      %same : {G.unfold(15n,True{},G.Block{G.plug(alternative(False{},n),links,child)},env) ==
       G.Block{outer_two(G.unfold(14n,True{},G.descend(_,_,cell(False{},n)),framed(env)),G.unfold(15n,True{},child,moved(env,asked(False{},n,env,_))),
         G.unfold(15n,True{},child,moved(env,rooted(env))))} : G.Expr}
      {==}

def outer(k: Nat, +g: Bool, +n: Nat, +links: Nat, +env: G.Env, +i: Nat, +same: {S.visits(S.member(G.lookup(env,0n),7n)) == i : Nat}) ->
  {G.unfold(15n,True{},G.descend(k,links,alternative(g,n)),env) == alternatives(k,g,i,n) : G.Expr}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +child = G.descend(j,links,alternative(g,n))
      +whole = G.unfold(15n,True{},G.descend(1n+j,links,alternative(g,n)),env)
      +yes = G.unfold(15n,True{},child,moved(env,asked(g,n,env,i)))
      +no = G.unfold(15n,True{},child,moved(env,rooted(env)))
      %outer(j,g,n,links,moved(env,asked(g,n,env,i)),i,same) : {whole == G.Block{outer_two(cells(i,g,n),_,alternatives(j,g,i,n))} : G.Expr}
      %outer(j,g,n,links,moved(env,rooted(env)),i,same) : {whole == G.Block{outer_two(cells(i,g,n),yes,_)} : G.Expr}
      %inner(i,g,n,i,framed(env)) : {whole == G.Block{outer_two(_,yes,no)} : G.Expr}
      outer_step(g,n,child,links,env,i,same)

def expanded(+g: Bool, +n: Nat, +env: G.Env, +o: Nat, +i: Nat, +rows: {S.visits(S.member(G.lookup(env,0n),6n)) == o : Nat},
             +same: {S.visits(S.member(G.lookup(env,0n),7n)) == i : Nat}) ->
  {G.prepare(capped(g,n),env) == program(alternatives(o,g,i,n)) : G.Expr}:
  +to : G.Env = G.Bind{3n,S.apply(~S.column,S.member(G.lookup(env,0n),5n),S.apply(~S.pair,G.lookup(env,1n),S.word(0n))),env}
  %outer(o,g,n,o,to,i,same) : {G.prepare(capped(g,n),env) == program(_) : G.Expr}
  %rows : {G.prepare(capped(g,n),env) == program(G.unfold(15n,True{},G.descend(_,_,alternative(g,n)),to)) : G.Expr}
  {==}

# The names each search is run with.
def called(+env: G.Env) -> G.Env:
  +row = S.apply(~S.index,S.member(G.lookup(env,0n),7n),G.lookup(env,5n))
  +e : G.Env = G.Bind{6n,row,env}
  G.Bind{9n,S.widen32(G.lookup(e,4n)),G.Bind{8n,S.widen32(S.member(G.lookup(e,6n),4n)),G.Bind{7n,G.lookup(e,0n),e}}}

def inner_shown(+env: G.Env, call: S.Value, next: S.Value) -> S.Value:
  +row = S.apply(~S.index,S.member(G.lookup(env,0n),7n),G.lookup(env,5n))
  S.choose(S.binary(S.SignedGe{},S.Exact{},G.lookup(env,5n),S.word(0n)),S.seq(row,S.choose(S.binary(S.SignedGe{},S.Exact{},
    S.seq(G.lookup(env,0n),S.seq(S.widen32(S.member(row,4n)),S.seq(S.widen32(G.lookup(env,4n)),call))),S.word(0n)),S.bit(True{}),
    S.seq(S.widen32(S.member(row,18n)),next))),S.bit(False{}))

def inner_run(+code: G.Expr, +child: G.Expr, +env: G.Env, p: S.Policy) ->
  {G.execute(G.Block{inner_at(code,child)},env,p) == inner_shown(env,G.execute(code,called(env),p),G.execute(child,onward(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def inner_value(k: Nat, +g: Bool, +n: Nat, +p: S.Policy, +env: G.Env) -> S.Value:
  +o = G.lookup(env,0n)
  V.inner(k,g,True{},n,p,o,S.member(o,5n),S.member(o,6n),S.member(o,7n),G.lookup(env,4n),G.lookup(env,5n))

def reply(+g: Bool, +n: Nat, +p: S.Policy, +env: G.Env) -> S.Value:
  +o = G.lookup(env,7n)
  V.gate(g,V.fits(S.member(o,5n),S.member(o,6n),G.lookup(env,8n)),Q.answer(n,p,env))

def test(+env: G.Env, p: S.Policy) ->
  {G.execute(condition(Requires.rules()),env,p) == V.fits(S.member(G.lookup(env,7n),5n),S.member(G.lookup(env,7n),6n),G.lookup(env,8n)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def replied(g: Bool, +n: Nat, +env: G.Env, +p: S.Policy) -> {G.execute(tested(g,Q.code(n)),env,p) == reply(g,n,p,env) : S.Value}:
  match g:
    case False{}: Q.source(n,env,p)
    case True{}:
      %test(env,p) : {G.execute(tested(True{},Q.code(n)),env,p) == S.choose(_,Q.answer(n,p,env),S.Fault{}) : S.Value}
      %Q.source(n,env,p) : {G.execute(tested(True{},Q.code(n)),env,p) == S.choose(G.execute(condition(Requires.rules()),env,p),_,S.Fault{}) : S.Value}
      {==}

def inner_source(k: Nat, +g: Bool, +n: Nat, +p: S.Policy, +env: G.Env) -> {G.execute(cells(k,g,n),env,p) == inner_value(k,g,n,p,env) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      %inner_source(j,g,n,p,onward(env)) : {G.execute(cells(1n+j,g,n),env,p) == inner_shown(env,reply(g,n,p,called(env)),_) : S.Value}
      %replied(g,n,called(env),p) : {G.execute(cells(1n+j,g,n),env,p) == inner_shown(env,_,G.execute(cells(j,g,n),onward(env),p)) : S.Value}
      inner_run(tested(g,Q.code(n)),cells(j,g,n),env,p)

# The two ways on differ only in the name of the inner answer.
def answered(+env: G.Env, +v: S.Value) -> G.Env:
  G.Bind{18n,v,rooted(env)}

def outer_shown(+env: G.Env, +asked: S.Value, one: S.Value, two: S.Value) -> S.Value:
  +i = S.widen32(G.lookup(env,3n))
  +t = S.member(G.lookup(env,0n),6n)
  +v4 = V.read(t,i,0n)
  +next = V.read(t,i,4n)
  +whole = S.seq(first(env),asked)
  S.choose(S.binary(S.SignedGe32{},S.Exact{},G.lookup(env,3n),S.word(0n)),S.seq(v4,S.choose(S.binary(S.And{},S.Exact{},S.binary(S.Ne{},S.Exact{},v4,S.word(0n)),
    S.binary(S.Eq{},S.Exact{},S.widen32(V.read(S.member(G.lookup(env,0n),1n),S.widen32(v4),1n)),G.lookup(env,2n))),
    S.seq(whole,S.choose(whole,S.bit(True{}),S.seq(next,one))),S.seq(next,two))),S.bit(False{}))

def outer_run(+walk: G.Expr, +child: G.Expr, +env: G.Env, p: S.Policy) ->
  {G.execute(G.Block{outer_at(walk,child)},env,p) == outer_shown(env,G.execute(walk,framed(env),p),
     G.execute(child,moved(env,answered(env,S.seq(first(env),G.execute(walk,framed(env),p)))),p),G.execute(child,moved(env,rooted(env)),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def outer_value(k: Nat, +g: Bool, +m: Nat, +n: Nat, +p: S.Policy, +env: G.Env) -> S.Value:
  +o = G.lookup(env,0n)
  V.outer(k,m,g,True{},n,p,o,S.member(o,1n),S.member(o,5n),S.member(o,6n),S.member(o,7n),S.member(o,9n),G.lookup(env,2n),G.lookup(env,3n))

def outer_source(k: Nat, +g: Bool, +m: Nat, +n: Nat, +p: S.Policy, +env: G.Env) -> {G.execute(alternatives(k,g,m,n),env,p) == outer_value(k,g,m,n,p,env) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +child = alternatives(j,g,m,n)
      +asked = G.execute(cells(m,g,n),framed(env),p)
      +there = moved(env,answered(env,S.seq(first(env),asked)))
      %inner_source(m,g,n,p,framed(env)) : {G.execute(alternatives(1n+j,g,m,n),env,p) == outer_shown(env,_,outer_value(j,g,m,n,p,there),outer_value(j,g,m,n,p,moved(env,rooted(env)))) : S.Value}
      %outer_source(j,g,m,n,p,there) : {G.execute(alternatives(1n+j,g,m,n),env,p) == outer_shown(env,asked,_,outer_value(j,g,m,n,p,moved(env,rooted(env)))) : S.Value}
      %outer_source(j,g,m,n,p,moved(env,rooted(env))) : {G.execute(alternatives(1n+j,g,m,n),env,p) == outer_shown(env,asked,G.execute(child,there,p),_) : S.Value}
      outer_run(cells(m,g,n),child,env,p)

def program_value(+k: Nat, +g: Bool, +m: Nat, +n: Nat, +p: S.Policy, +env: G.Env) -> S.Value:
  +o = G.lookup(env,0n)
  V.walk(k,m,g,True{},n,p,o,S.member(o,1n),S.member(o,5n),S.member(o,6n),S.member(o,7n),S.member(o,9n),G.lookup(env,1n),G.lookup(env,2n))

def entered(+env: G.Env) -> G.Env:
  G.Bind{3n,V.read(S.member(G.lookup(env,0n),5n),G.lookup(env,1n),0n),env}

def program_run(+walk: G.Expr, +env: G.Env, p: S.Policy) ->
  {G.execute(program(walk),env,p) == S.seq(V.read(S.member(G.lookup(env,0n),5n),G.lookup(env,1n),0n),G.execute(walk,entered(env),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+k: Nat, +g: Bool, +m: Nat, +n: Nat, +p: S.Policy, +env: G.Env) -> {G.execute(program(alternatives(k,g,m,n)),env,p) == program_value(k,g,m,n,p,env) : S.Value}:
  %outer_source(k,g,m,n,p,entered(env)) : {G.execute(program(alternatives(k,g,m,n)),env,p) == S.seq(V.read(S.member(G.lookup(env,0n),5n),G.lookup(env,1n),0n),_) : S.Value}
  program_run(alternatives(k,g,m,n),env,p)

# Any number of rounds, with each walk bounded by its table.
def evaluated(+g: Bool, +n: Nat, +p: S.Policy, +env: G.Env, +o: Nat, +i: Nat, rows: {S.visits(S.member(G.lookup(env,0n),6n)) == o : Nat},
              same: {S.visits(S.member(G.lookup(env,0n),7n)) == i : Nat}) -> {G.eval(capped(g,n),env,p) == program_value(o,g,i,n,p,env) : S.Value}:
  +code = program(alternatives(o,g,i,n))
  Q.ran(capped(g,n),code,env,p,program_value(o,g,i,n,p,env),Equal.sym(G.Expr,G.prepare(capped(g,n),env),code,expanded(g,n,env,o,i,rows,same)),source(o,g,i,n,p,env))
