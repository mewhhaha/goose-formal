import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./RegionCacheSource.bend as Y
import ./RelativeCache.bend as RC
import ./RelativeFrame.bend as RF
import ./RelativeRule.bend as R
import ./RelativeSource.bend as RS
import ./Rename.bend as M
import ./RenameQuery.bend as Q
import ./Requires.bend as K
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./StorageCache.bend as FC
import ./StorageFrame.bend as FF
import ./StorageGraph.bend as H
import ./StorageRule.bend as F
import ./StorageSource.bend as FS
import ./TailFrames.bend as B
import ./TailParts.bend as T
import ./TailRule.bend as U

# What the renamed query reads in the caller's environment.
def pulled(m: M.Names,+env: G.Env) -> G.Env:
  match m:
    case M.NoSlots{}: G.EmptyEnv{}
    case M.Slot{a,b,rest}: G.Bind{a,G.lookup(env,b),pulled(rest,env)}

# The entry condition of both queries, in front of the called body.
def condition(+owner: Nat,+key: Nat) -> G.Expr:
  G.RankedStorage{owner,5n,4n,key,S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n},S.Elements{0n,5n,9n,1n,2n,2n,1n},13n,4n,0n}

def asked(check: Bool,+test: G.Expr,+tree: G.Expr) -> G.Expr:
  Bool.pick(G.Expr,check,G.If{test,G.Block{G.Expanded{tree}},G.Abort{}},G.Block{G.Expanded{tree}})

# A call with an entry check, once the called body is known.
def passed(+test: G.Expr,+tree: G.Expr,+env: G.Env,+xs: U.Rows(),+r: X.Reply,+ok: Bool,
           go: @+yes: {ok == True{} : Bool} -> {G.execute(tree,env,S.Exact{}) == X.value(xs,r) : S.Value}) ->
  {S.choose(S.bit(ok),G.execute(tree,env,S.Exact{}),S.Fault{}) == X.value(xs,Bool.pick(X.Reply,ok,r,X.Failed{})) : S.Value}:
  match ok:
    case True{}: go({==})
    case False{}: {==}

def called(+check: U.Mode,+test: G.Expr,+tree: G.Expr,+env: G.Env,+xs: U.Rows(),+r: X.Reply,+ok: Bool,
           known: {G.execute(test,env,U.policy(check)) == S.bit(ok) : S.Value},
           go: @+yes: {Bool.pick(Bool,U.strict(check),ok,True{}) == True{} : Bool} -> {G.execute(tree,env,U.policy(check)) == X.value(xs,r) : S.Value}) ->
  {G.execute(asked(U.strict(check),test,tree),env,U.policy(check)) == X.value(xs,U.allow(check,ok,r)) : S.Value}:
  match check:
    case U.Plain{+p}: go({==})
    case U.Checked{}:
      %Equal.sym(S.Value,G.execute(test,env,U.policy(check)),S.bit(ok),known) :
        {S.choose(_,G.execute(tree,env,U.policy(check)),S.Fault{}) == X.value(xs,Bool.pick(X.Reply,ok,r,X.Failed{})) : S.Value}
      passed(test,tree,env,xs,r,ok,go)

def fixed_env(+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) -> G.Env:
  G.Bind{N.tail56(),S.word(k),G.Bind{N.tail55(),Y.input(xs,zs),outer}}

def relative_env(+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) -> G.Env:
  G.Bind{N.tail113(),S.bit(True{}),G.Bind{N.tail112(),S.word(k),G.Bind{N.tail111(),Y.input(xs,zs),outer}}}

# The query's theorem states the same run in other words. Each renaming is
# proved for variables, so that the called body stays closed.
def respelled(+a: G.Expr,+b: G.Expr,+same: {a == b : G.Expr},+p: S.Policy,+q: S.Policy,+mode: {p == q : S.Policy},+env: G.Env,
              +xs: U.Rows(),+zs: U.Rows(),+k: Nat,+s: S.Schedule,
              known: {G.execute(a,env,p) == X.value(xs,F.run(s,p,xs,zs,D.At{k})) : S.Value}) ->
  {G.execute(b,env,q) == X.value(xs,F.run(s,q,xs,zs,D.At{k})) : S.Value}:
  %same : {G.execute(_,env,q) == X.value(xs,F.run(s,q,xs,zs,D.At{k})) : S.Value}
  %mode : {G.execute(a,env,_) == X.value(xs,F.run(s,_,xs,zs,D.At{k})) : S.Value}
  known

def spelled(+check: U.Mode) -> {FC.policy(U.strict(check),U.policy(check)) == U.policy(check) : S.Policy}:
  match check:
    case U.Checked{}: {==}
    case U.Plain{+p}: {==}

def storage_tree(+check: Bool,+links: Nat,+n: Nat) -> {FS.tree(check,links,n) == G.descend(n,links,FS.frame(check)) : G.Expr}:
  {==}

def storage_done(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+past: G.Env,+ok: H.Need(U.strict(check),F.plan(xs,zs),xs,zs,D.At{k})) ->
  {G.execute(G.descend(1n+S.rows(zs),1n+S.rows(xs),FS.frame(U.strict(check))),FF.input(Y.input(xs,zs),S.word(k),past),U.policy(check)) ==
   X.value(xs,F.run(F.plan(xs,zs),U.policy(check),xs,zs,D.At{k})) : S.Value}:
  respelled(FS.tree(U.strict(check),1n+S.rows(xs),1n+S.rows(zs)),G.descend(1n+S.rows(zs),1n+S.rows(xs),FS.frame(U.strict(check))),
    storage_tree(U.strict(check),1n+S.rows(xs),1n+S.rows(zs)),FC.policy(U.strict(check),U.policy(check)),U.policy(check),spelled(check),
    FF.input(Y.input(xs,zs),S.word(k),past),xs,zs,k,F.plan(xs,zs),
    FS.execute(U.strict(check),U.policy(check),xs,zs,k,1n+S.rows(zs),F.plan(xs,zs),{==},past,ok))

def storage_ready(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env,+ok: H.Need(U.strict(check),F.plan(xs,zs),xs,zs,D.At{k})) ->
  {G.execute(G.descend(1n+S.rows(zs),1n+S.rows(xs),B.body(U.strict(check),N.tail_storage())),fixed_env(xs,zs,k,outer),U.policy(check)) ==
   X.value(xs,F.run(F.plan(xs,zs),U.policy(check),xs,zs,D.At{k})) : S.Value}:
  +new = fixed_env(xs,zs,k,outer)
  +past = pulled(M.slots(N.storage_names()),new)
  +old = FF.input(Y.input(xs,zs),S.word(k),past)
  +goal = X.value(xs,F.run(F.plan(xs,zs),U.policy(check),xs,zs,D.At{k}))
  %Equal.sym(G.Expr,B.body(U.strict(check),N.tail_storage()),M.move(FS.frame(U.strict(check)),N.storage_names()),B.storage(U.strict(check))) :
    {G.execute(G.descend(1n+S.rows(zs),1n+S.rows(xs),_),new,U.policy(check)) == goal : S.Value}
  Equal.trans(S.Value,G.execute(G.descend(1n+S.rows(zs),1n+S.rows(xs),M.move(FS.frame(U.strict(check)),N.storage_names())),new,U.policy(check)),
    G.execute(G.descend(1n+S.rows(zs),1n+S.rows(xs),FS.frame(U.strict(check))),old,U.policy(check)),goal,
    Q.query(1n+S.rows(zs),1n+S.rows(xs),FS.frame(U.strict(check)),N.storage_names(),new,old,U.policy(check),B.storage_good(U.strict(check)),{==}),
    storage_done(check,xs,zs,k,past,ok))

# The depth and the schedule stay opaque while the two spellings of the
# code and of the answer are compared.
def relative_at(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+n: Nat,+s: S.Schedule,
                +eq: {S.schedule(n,1n+S.rows(xs)) == s : S.Schedule},+past: G.Env,+ok: H.Need(U.strict(check),s,xs,zs,D.At{k})) ->
  {G.execute(G.descend(n,1n+S.rows(xs),RS.frame(U.strict(check))),RF.input(Y.input(xs,zs),S.word(k),S.bit(True{}),past),U.policy(check)) ==
   X.value(xs,R.run(s,True{},U.policy(check),False{},xs,zs,D.At{k})) : S.Value}:
  match check:
    case U.Checked{}: RS.execute(True{},True{},U.policy(check),xs,zs,k,n,s,eq,past,ok)
    case U.Plain{+p}: RS.execute(False{},True{},U.policy(check),xs,zs,k,n,s,eq,past,ok)

def relative_done(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+past: G.Env,+ok: H.Need(U.strict(check),F.plan(xs,zs),xs,zs,D.At{k})) ->
  {G.execute(G.descend(1n+S.rows(zs),1n+S.rows(xs),RS.frame(U.strict(check))),RF.input(Y.input(xs,zs),S.word(k),S.bit(True{}),past),U.policy(check)) ==
   X.value(xs,R.run(F.plan(xs,zs),True{},U.policy(check),False{},xs,zs,D.At{k})) : S.Value}:
  relative_at(check,xs,zs,k,1n+S.rows(zs),F.plan(xs,zs),{==},past,ok)

def relative_ready(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env,+ok: H.Need(U.strict(check),F.plan(xs,zs),xs,zs,D.At{k})) ->
  {G.execute(G.descend(1n+S.rows(zs),1n+S.rows(xs),B.body(U.strict(check),N.tail_relative())),relative_env(xs,zs,k,outer),U.policy(check)) ==
   X.value(xs,R.run(F.plan(xs,zs),True{},U.policy(check),False{},xs,zs,D.At{k})) : S.Value}:
  +new = relative_env(xs,zs,k,outer)
  +past = pulled(M.slots(N.relative_names()),new)
  +old = RF.input(Y.input(xs,zs),S.word(k),S.bit(True{}),past)
  +goal = X.value(xs,R.run(F.plan(xs,zs),True{},U.policy(check),False{},xs,zs,D.At{k}))
  %Equal.sym(G.Expr,B.body(U.strict(check),N.tail_relative()),M.move(RS.frame(U.strict(check)),N.relative_names()),B.relative(U.strict(check))) :
    {G.execute(G.descend(1n+S.rows(zs),1n+S.rows(xs),_),new,U.policy(check)) == goal : S.Value}
  Equal.trans(S.Value,G.execute(G.descend(1n+S.rows(zs),1n+S.rows(xs),M.move(RS.frame(U.strict(check)),N.relative_names())),new,U.policy(check)),
    G.execute(G.descend(1n+S.rows(zs),1n+S.rows(xs),RS.frame(U.strict(check))),old,U.policy(check)),goal,
    Q.query(1n+S.rows(zs),1n+S.rows(xs),RS.frame(U.strict(check)),N.relative_names(),new,old,U.policy(check),B.relative_good(U.strict(check)),{==}),
    relative_done(check,xs,zs,k,past,ok))

def storage(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {G.execute(asked(U.strict(check),condition(N.tail55(),N.tail56()),G.descend(1n+S.rows(zs),1n+S.rows(xs),B.body(U.strict(check),N.tail_storage()))),
     fixed_env(xs,zs,k,outer),U.policy(check)) == X.value(xs,U.fixed(check,xs,zs,k)) : S.Value}:
  called(check,condition(N.tail55(),N.tail56()),G.descend(1n+S.rows(zs),1n+S.rows(xs),B.body(U.strict(check),N.tail_storage())),
    fixed_env(xs,zs,k,outer),xs,F.run(F.plan(xs,zs),U.policy(check),xs,zs,D.At{k}),H.allowed(xs,zs,k),{==},
    +ok => storage_ready(check,xs,zs,k,outer,ok))

def relative(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {G.execute(asked(U.strict(check),condition(N.tail111(),N.tail112()),G.descend(1n+S.rows(zs),1n+S.rows(xs),B.body(U.strict(check),N.tail_relative()))),
     relative_env(xs,zs,k,outer),U.policy(check)) == X.value(xs,U.relative(check,xs,zs,k)) : S.Value}:
  called(check,condition(N.tail111(),N.tail112()),G.descend(1n+S.rows(zs),1n+S.rows(xs),B.body(U.strict(check),N.tail_relative())),
    relative_env(xs,zs,k,outer),xs,R.run(F.plan(xs,zs),True{},U.policy(check),False{},xs,zs,D.At{k}),H.allowed(xs,zs,k),{==},
    +ok => relative_ready(check,xs,zs,k,outer,ok))

# The call text inside a level.
def storage_call(+check: Bool,+d: Nat,+n: Nat,+child: G.Expr) ->
  {T.part(check,d,n,child,T.fixed()) ==
   G.Call{N.tail_call8(),G.Let{N.tail55(),G.Name{N.tail0()},G.Let{N.tail56(),G.Widen32{G.Column{G.Member{N.tail0(),4n},G.Pair{G.Name{N.tail54()},G.Integer{10n}}}},
     asked(check,condition(N.tail55(),N.tail56()),G.descend(d,n,B.body(check,N.tail_storage())))}}} : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def first_call(+check: Bool,+d: Nat,+n: Nat,+child: G.Expr) ->
  {T.part(check,d,n,child,T.first()) ==
   G.Call{N.tail_call14(),G.Let{N.tail111(),G.Name{N.tail0()},G.Let{N.tail112(),G.Column{G.Member{N.tail0(),5n},G.Pair{G.Name{N.tail30()},G.Integer{1n}}},G.Let{N.tail113(),G.Boolean{True{}},
     asked(check,condition(N.tail111(),N.tail112()),G.descend(d,n,B.body(check,N.tail_relative())))}}}} : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def second_call(+check: Bool,+d: Nat,+n: Nat,+child: G.Expr) ->
  {T.part(check,d,n,child,T.second()) ==
   G.Call{N.tail_call14(),G.Let{N.tail111(),G.Name{N.tail0()},G.Let{N.tail112(),G.Name{N.tail1()},G.Let{N.tail113(),G.Boolean{True{}},
     asked(check,condition(N.tail111(),N.tail112()),G.descend(d,n,B.body(check,N.tail_relative())))}}}} : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}
