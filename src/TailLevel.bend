import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./GuardFrame.bend as F
import ./ImageTypeRule.bend as X
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./StorageCache.bend as E
import ./TailAgree.bend as A
import ./TailCalls.bend as R
import ./TailFrames.bend as B
import ./TailLoop.bend as L
import ./TailMemo.bend as M
import ./TailParts.bend as T
import ./TailQueries.bend as Q
import ./TailRule.bend as U
import ./TailScan.bend as Z
import ./TailSource.bend as P
import ./TailValue.bend as V

# The nested calls of one level, each in the environment that the rule
# asks for. The budgets come from the outermost call, so the rows keep
# their number m.
def links(xs: U.Rows()) -> Nat:
  1n+S.rows(xs)

def code(+m: Nat,+check: U.Mode,+xs: U.Rows(),+child: G.Expr,+e: G.Expr) -> G.Expr:
  T.part(U.strict(check),1n+m,links(xs),child,e)

def call(+p: S.Policy,+e: G.Expr) -> V.Call():
  +env => +_ => +_ => G.execute(e,env,p)

def load(+m: Nat,+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env,+child: G.Expr) ->
  {G.execute(code(m,check,xs,child,T.get()),M.start(xs,ys,i,outer),U.policy(check)) ==
   S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),E.encode(U.lookup(ys,i))) : S.Value}:
  %Equal.sym(G.Expr,code(m,check,xs,child,T.get()),T.enforced(U.strict(check),M.get(24n)),M.get_call(U.strict(check),1n+m,links(xs),child)) :
    {G.execute(_,M.start(xs,ys,i,outer),U.policy(check)) ==
     S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),U.fits(check,i)),E.encode(U.lookup(ys,i))) : S.Value}
  M.load(check,xs,ys,i,outer)

def base(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env) -> G.Env:
  V.base(M.start(xs,ys,i,outer),S.word(0n),S.word(i))

def root_text(+tree: G.Expr) -> G.Expr:
  G.Call{N.tail_call2(),G.Let{N.tail8(),G.Name{N.tail0()},G.Let{N.tail9(),G.Name{N.tail1()},tree}}}

def root(+m: Nat,+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env,+child: G.Expr,+inside: {X.outside(i,ys) == False{} : Bool}) ->
  {G.execute(code(m,check,xs,child,T.root()),base(xs,ys,i,outer),U.policy(check)) == A.rooted(xs,S.row_at(ys,i)) : S.Value}:
  %Equal.sym(G.Expr,code(m,check,xs,child,T.root()),root_text(M.root_code(U.strict(check))),M.root_call(U.strict(check),1n+m,links(xs),child)) :
    {G.execute(_,base(xs,ys,i,outer),U.policy(check)) == A.rooted(xs,S.row_at(ys,i)) : S.Value}
  M.root(check,xs,ys,i,base(xs,ys,i,outer),inside)

def size_text(+tree: G.Expr) -> G.Expr:
  G.Call{N.tail_call3(),G.Let{N.tail11(),G.Name{N.tail0()},G.Let{N.tail12(),G.Name{N.tail1()},tree}}}

def size(+m: Nat,+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+ok: {S.rows(ys) == m : Nat},+i: Nat,+outer: G.Env,+child: G.Expr) ->
  {R.heavy(G.execute(code(m,check,xs,child,T.size()),base(xs,ys,i,outer),U.policy(check))) == X.value(xs,U.size(check,xs,ys,i)) : S.Value}:
  +goal = X.value(xs,U.size(check,xs,ys,i))
  +env = base(xs,ys,i,outer)
  %Equal.sym(G.Expr,code(m,check,xs,child,T.size()),size_text(R.sized(U.strict(check),G.Expanded{R.layout(U.strict(check),1n+m,links(xs))})),
    R.size_call(U.strict(check),1n+m,links(xs),child)) : {R.heavy(G.execute(_,env,U.policy(check))) == goal : S.Value}
  %ok : {R.heavy(G.execute(size_text(R.sized(U.strict(check),G.Expanded{R.layout(U.strict(check),1n+_,links(xs))})),env,U.policy(check))) == goal : S.Value}
  R.size(check,xs,ys,i,env)

def run_text(+tree: G.Expr) -> G.Expr:
  G.Call{N.tail_call6(),G.Let{N.tail31(),G.Name{N.tail0()},G.Let{N.tail32(),G.Name{N.tail30()},tree}}}

def run_tree(+check: Bool,+d: Nat,+n: Nat) -> G.Expr:
  R.frame(check,G.Expanded{R.layout(check,d,n)},F.fields(n))

def run(+m: Nat,+check: U.Mode,+xs: U.Rows(),+env: G.Env,+child: G.Expr) ->
  A.Held(m,+e => +ws => A.Run(check,xs,ws,call(U.policy(check),code(m,check,xs,child,T.run())),e),xs,env):
  +zs => +ok => +k =>
    +goal = X.value(xs,U.self(check,xs,zs,k))
    +e : G.Env = G.Bind{N.tail30(),S.word(k),A.held_env(env,xs,zs)}
    %Equal.sym(G.Expr,code(m,check,xs,child,T.run()),run_text(run_tree(U.strict(check),1n+m,links(xs))),R.run_call(U.strict(check),1n+m,links(xs),child)) :
      {G.execute(_,e,U.policy(check)) == goal : S.Value}
    %ok : {G.execute(run_text(run_tree(U.strict(check),1n+_,links(xs))),e,U.policy(check)) == goal : S.Value}
    R.run(check,xs,zs,k,e)

def self_call(+m: Nat,+check: U.Mode,+xs: U.Rows(),+child: G.Expr) ->
  {code(m,check,xs,child,T.self()) == G.Call{N.tail_call0(),G.Let{N.tail0(),G.Name{N.tail0()},G.Let{N.tail1(),G.Name{N.tail30()},child}}} : G.Expr}:
  match check:
    case U.Checked{}: {==}
    case U.Plain{+p}: {==}

def Level(+m: Nat,+check: U.Mode,+xs: U.Rows(),+n: Nat,+tree: G.Expr) -> Type:
  @+zs: U.Rows() -> @+ok: {S.rows(zs) == m : Nat} -> @+i: Nat -> @+outer: G.Env ->
  {G.execute(tree,M.start(xs,zs,i,outer),U.policy(check)) == X.value(xs,U.run(n,check,xs,zs,i)) : S.Value}

def down(+m: Nat,+check: U.Mode,+xs: U.Rows(),+n: Nat,+env: G.Env,+child: G.Expr,ih: Level(m,check,xs,n,child)) ->
  A.Held(m,+e => +_ => A.Child(m,check,xs,n,call(U.policy(check),code(m,check,xs,child,T.self())),e),xs,env):
  +zs => +ok => +k => +ws => +ok =>
    +e = A.grown_env(A.held_env(env,xs,zs),xs,k,False{},ws)
    %Equal.sym(G.Expr,code(m,check,xs,child,T.self()),G.Call{N.tail_call0(),G.Let{N.tail0(),G.Name{N.tail0()},G.Let{N.tail1(),G.Name{N.tail30()},child}}},self_call(m,check,xs,child)) :
      {G.execute(_,e,U.policy(check)) == X.value(xs,U.run(n,check,xs,ws,k)) : S.Value}
    ih(ws,ok,k,e)

def scan_text(+tree: G.Expr) -> G.Expr:
  G.Let{N.tail108(),G.Boolean{False{}},G.Let{N.tail109(),G.Share{tree},G.Pair{G.If{G.First{G.Name{N.tail109()}},G.Boolean{False{}},G.Name{N.tail52()}},G.Second{G.Name{N.tail109()}}}}}

def scan_call(+check: Bool,+d: Nat,+n: Nat,+child: G.Expr) ->
  {T.part(check,d,n,child,T.scan()) == scan_text(T.part(check,d,n,child,N.tail_loop())) : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def answer(v: S.Value) -> S.Value:
  S.chain(v,+q => V.both(S.choose(S.first(q),S.bit(False{}),S.bit(True{})),S.second(q)))

def turned(+xs: U.Rows(),+r: X.Reply) -> {answer(X.value(xs,U.flip(r))) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: {==}
    case X.Flagged{False{},zs}: {==}

def scan(+m: Nat,+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env,+child: G.Expr) ->
  A.Held(m,+e => +_ => A.Scans(m,check,xs,i,+e => +_ => +_ => +_ => G.execute(code(m,check,xs,child,T.scan()),e,U.policy(check)),e),xs,base(xs,ys,i,outer)):
  +ts => +_ => +k => +a => +ws => +b => +zs => +ok => +j =>
    +n = links(xs)
    +env = A.scan_env(A.asked_env(A.grown_env(A.held_env(base(xs,ys,i,outer),xs,ts),xs,k,a,ws),xs,b,zs),j)
    +r = A.fields(check,xs,zs,i,j)
    +goal = X.value(xs,r)
    +tree = L.loop(n,L.one(m,check,xs,child),L.two(m,check,xs,child))
    %Equal.sym(G.Expr,code(m,check,xs,child,T.scan()),scan_text(T.part(U.strict(check),1n+m,n,child,N.tail_loop())),scan_call(U.strict(check),1n+m,n,child)) :
      {G.execute(_,env,U.policy(check)) == goal : S.Value}
    %Equal.sym(G.Expr,T.part(U.strict(check),1n+m,n,child,N.tail_loop()),tree,L.loop_text(U.strict(check),1n+m,n,child)) :
      {G.execute(scan_text(_),env,U.policy(check)) == goal : S.Value}
    %Equal.sym(S.Value,G.execute(tree,G.Bind{N.tail108(),S.bit(False{}),env},U.policy(check)),X.value(xs,U.flip(r)),
      L.scan(n,m,check,xs,i,child)(G.Bind{N.tail108(),S.bit(False{}),env},zs,ok,j,{==},{==},{==},{==})) : {answer(_) == goal : S.Value}
    turned(xs,r)

def fields_tree(+check: Bool,+d: Nat,+n: Nat) -> G.Expr:
  Q.asked(check,Q.condition(N.tail111(),N.tail112()),G.descend(d,n,B.body(check,N.tail_relative())))

def element(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+live: Bool,+j: Nat,+env: G.Env) ->
  {S.bind(S.within(live,S.word(j)),+v => G.execute(fields_tree(U.strict(check),1n+S.rows(zs),links(xs)),
     G.Bind{N.tail113(),S.bit(True{}),G.Bind{N.tail112(),v,G.Bind{N.tail111(),Y.input(xs,zs),env}}},U.policy(check))) ==
   X.value(xs,Bool.pick(X.Reply,live,U.relative(check,xs,zs,j),X.Failed{})) : S.Value}:
  match live:
    case False{}: {==}
    case True{}: Q.relative(check,xs,zs,j,env)

def first_text(+tree: G.Expr) -> G.Expr:
  G.Call{N.tail_call14(),G.Let{N.tail111(),G.Name{N.tail0()},G.Let{N.tail112(),G.Column{G.Member{N.tail0(),5n},G.Pair{G.Name{N.tail30()},G.Integer{1n}}},G.Let{N.tail113(),G.Boolean{True{}},tree}}}}

def second_text(+tree: G.Expr) -> G.Expr:
  G.Call{N.tail_call14(),G.Let{N.tail111(),G.Name{N.tail0()},G.Let{N.tail112(),G.Name{N.tail1()},G.Let{N.tail113(),G.Boolean{True{}},tree}}}}

def first(+m: Nat,+check: U.Mode,+xs: U.Rows(),+env: G.Env,+child: G.Expr) ->
  A.Held(m,+e => +_ => A.Firsts(m,check,xs,call(U.policy(check),code(m,check,xs,child,T.first())),e),xs,env):
  +ts => +_ => +k => +a => +ws => +b => +us => +_ => +j => +zs => +ok =>
    +e = A.prefix_env(A.asked_env(A.grown_env(A.held_env(env,xs,ts),xs,k,a,ws),xs,b,us),xs,zs,j)
    +goal = X.value(xs,U.element(check,xs,zs,k))
    %Equal.sym(G.Expr,code(m,check,xs,child,T.first()),first_text(fields_tree(U.strict(check),1n+m,links(xs))),Q.first_call(U.strict(check),1n+m,links(xs),child)) :
      {G.execute(_,e,U.policy(check)) == goal : S.Value}
    %ok : {G.execute(first_text(fields_tree(U.strict(check),1n+_,links(xs))),e,U.policy(check)) == goal : S.Value}
    element(check,xs,zs,Nat.is_lt(k,S.rows(zs)),S.cell(S.row_at(zs,k),1n),e)

def second(+m: Nat,+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env,+child: G.Expr) ->
  A.Held(m,+e => +_ => A.Agains(m,check,xs,i,call(U.policy(check),code(m,check,xs,child,T.second())),e),xs,base(xs,ys,i,outer)):
  +ts => +_ => +k => +a => +ws => +b => +us => +_ => +j => +vs => +_ => +c => +zs => +ok =>
    +e = A.second_env(A.prefix_env(A.asked_env(A.grown_env(A.held_env(base(xs,ys,i,outer),xs,ts),xs,k,a,ws),xs,b,us),xs,vs,j),xs,c,zs)
    +goal = X.value(xs,U.relative(check,xs,zs,i))
    %Equal.sym(G.Expr,code(m,check,xs,child,T.second()),second_text(fields_tree(U.strict(check),1n+m,links(xs))),Q.second_call(U.strict(check),1n+m,links(xs),child)) :
      {G.execute(_,e,U.policy(check)) == goal : S.Value}
    %ok : {G.execute(second_text(fields_tree(U.strict(check),1n+_,links(xs))),e,U.policy(check)) == goal : S.Value}
    Q.relative(check,xs,zs,i,e)

def put(+m: Nat,+check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env,+child: G.Expr) ->
  A.Saved(check,xs,i,+e => +_ => +_ => +_ => G.execute(code(m,check,xs,child,T.save()),e,U.policy(check)),base(xs,ys,i,outer)):
  %Equal.sym(G.Expr,code(m,check,xs,child,T.save()),T.enforced(U.strict(check),M.set(24n)),M.set_call(U.strict(check),1n+m,links(xs),child)) :
    A.Saved(check,xs,i,+e => +_ => +_ => +_ => G.execute(_,e,U.policy(check)),base(xs,ys,i,outer))
  M.put(check,xs,ys,i,outer)

# The source rebinds the rows in place, and the cache word under a new name.
def flags(+m: Nat,+check: U.Mode,+xs: U.Rows(),+child: G.Expr) ->
  {G.replaces(N.tail5(),code(m,check,xs,child,T.get())) == False{} : Bool}:
  match check:
    case U.Checked{}: {==}
    case U.Plain{+p}: {==}

def refreshed(+m: Nat,+check: U.Mode,+xs: U.Rows(),+child: G.Expr) ->
  {G.replaces(N.tail0(),code(m,check,xs,child,T.save())) == True{} : Bool}:
  match check:
    case U.Checked{}: {==}
    case U.Plain{+p}: {==}
