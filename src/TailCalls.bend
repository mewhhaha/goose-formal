import Base
import ./BINDINGS.bend as N
import ./CheckedSize.bend as J
import ./Contracts.bend as K
import ./Goose.bend as G
import ./GuardFrame.bend as A
import ./GuardInvoke.bend as I
import ./ImageTypeRule.bend as X
import ./QueryAgreement.bend as Q
import ./RegionCache.bend as W
import ./RegionCacheSource.bend as Y
import ./RegionGraph.bend as M
import ./RegionRule.bend as RR
import ./RegionSource.bend as RS
import ./RegionVisitSource.bend as V
import ./RunFrame.bend as R
import ./RunRule.bend as RU
import ./SelfCall.bend as H
import ./Semantics.bend as S
import ./SizeCheckQuery.bend as B
import ./RegionCalls.bend as BB
import ./SizeClass.bend as D
import ./SizeGraph.bend as E
import ./SizePlan.bend as P
import ./TailParts.bend as T
import ./SharedSize.bend as L
import ./TailRule.bend as U
import ./TailScan.bend as F
import ./SizeTotal.bend as O
import ./TailValue.bend as VV

# A resolved recursion keeps a marker around its tree.
def sized(check: Bool,tree: G.Expr) -> G.Expr:
  match check:
    case False{}: G.Block{tree}
    case True{}: G.If{G.RankedLayout{N.size_owner(),5n,4n,N.size_id(),E.shape()},G.Block{tree},G.Abort{}}

def layout(check: Bool,+d: Nat,+n: Nat) -> G.Expr:
  match check:
    case False{}: Q.tree(d,n)
    case True{}: B.tree(d,n)

# cc_self_run inside a level.
def frame(+check: Bool,+tree: G.Expr,+walk: G.Expr) -> G.Expr:
  +code = A.frame(check,sized(check,tree),walk)
  Bool.pick(G.Expr,check,H.guard(H.self_check(),R.frame(H.guard(H.scan_check(),code))),R.frame(code))

def unmarked(+check: U.Mode,+tree: G.Expr,+walk: G.Expr,+env: G.Env) ->
  {G.execute(frame(U.strict(check),G.Expanded{tree},walk),env,U.policy(check)) == G.execute(frame(U.strict(check),tree,walk),env,U.policy(check)) : S.Value}:
  match check:
    case U.Checked{}: {==}
    case U.Plain{S.Exact{}}: {==}
    case U.Plain{S.Modulo{m}}: {==}

def run_call(+check: Bool,+d: Nat,+n: Nat,+child: G.Expr) ->
  {T.part(check,d,n,child,T.run()) ==
   G.Call{N.tail_call6(),G.Let{N.tail31(),G.Name{N.tail0()},G.Let{N.tail32(),G.Name{N.tail30()},frame(check,G.Expanded{layout(check,d,n)},A.fields(n))}}} : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def permitted(+xs: U.Rows(),+v: S.Value,+out: S.Value,+r: X.Reply,
              go: @+ok: {v == S.bit(True{}) : S.Value} -> {out == X.value(xs,r) : S.Value}) ->
  {S.choose(v,out,S.Fault{}) == X.value(xs,U.permit(v,r)) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Bit{True{}}}: go({==})
    case S.Good{S.Bit{False{}}}: {==}
    case S.Good{S.Word{_}}: {==}
    case S.Good{S.Limit{_,_}}: {==}
    case S.Good{S.Power{_}}: {==}
    case S.Good{S.Flags{_}}: {==}
    case S.Good{S.Int{_,_}}: {==}
    case S.Good{S.Float{_,_}}: {==}
    case S.Good{S.View{_,_,_}}: {==}
    case S.Good{S.Pair{_,_}}: {==}
    case S.Good{S.Buffer{_,_}}: {==}
    case S.Good{S.Table{_}}: {==}
    case S.Good{S.Row{_}}: {==}
    case S.Good{S.PendingRow{_}}: {==}
    case S.Good{S.EmptyRecord{}}: {==}
    case S.Good{S.Field{_,_,_}}: {==}

def enforced(+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env,
             go: @+ok: R.Allowed(xs,zs,k) -> {G.execute(R.frame(H.guard(H.scan_check(),A.program(True{},xs,zs))),R.input(xs,zs,k,outer),S.Exact{}) == RU.result(S.Exact{},xs,zs,k) : S.Value}) ->
  {G.execute(H.nested(xs,zs),R.input(xs,zs,k,outer),S.Exact{}) == X.value(xs,U.self(U.Checked{},xs,zs,k)) : S.Value}:
  +env = R.input(xs,zs,k,outer)
  +body = G.execute(R.frame(H.guard(H.scan_check(),A.program(True{},xs,zs))),env,S.Exact{})
  %Equal.sym(S.Value,G.execute(H.self_check(),env,S.Exact{}),R.require(xs,zs,k),H.inserted(xs,zs,k,outer)) :
    {S.choose(_,body,S.Fault{}) == X.value(xs,U.self(U.Checked{},xs,zs,k)) : S.Value}
  permitted(xs,R.require(xs,zs,k),body,RU.run(S.Exact{},xs,zs,k),go)

# The called program with its layout tree and field walk still opaque.
def shell(+check: Bool,+code: G.Expr) -> G.Expr:
  Bool.pick(G.Expr,check,H.guard(H.self_check(),R.frame(H.guard(H.scan_check(),code))),R.frame(code))

def spelled(+check: Bool,+d: Nat,+n: Nat,+walk: G.Expr) ->
  {frame(check,layout(check,d,n),walk) == shell(check,A.frame(check,A.child(check,d,n),walk)) : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def carried(+p: S.Policy,+from: G.Expr,+to: G.Expr,+env: G.Env,+out: S.Value,same: {from == to : G.Expr},
            done: {G.execute(to,env,p) == out : S.Value}) -> {G.execute(from,env,p) == out : S.Value}:
  %Equal.sym(G.Expr,from,to,same) : {G.execute(_,env,p) == out : S.Value}
  done

# The two spellings of the mode meet here, before the tree is opened.
def unchecked(+p: S.Policy,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {G.execute(shell(False{},A.program(False{},xs,zs)),R.input(xs,zs,k,outer),p) == X.value(xs,U.self(U.Plain{p},xs,zs,k)) : S.Value}:
  R.source(p,xs,zs,k,outer)

# The mode and the policy it stands for are compared as variables.
def moded(+check: U.Mode,+b: Bool,+q: S.Policy,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env,one: {U.strict(check) == b : Bool},two: {U.policy(check) == q : S.Policy},
          ok: {G.execute(shell(b,A.program(b,xs,zs)),R.input(xs,zs,k,outer),q) == X.value(xs,U.self(check,xs,zs,k)) : S.Value}) ->
  {G.execute(shell(U.strict(check),A.program(U.strict(check),xs,zs)),R.input(xs,zs,k,outer),U.policy(check)) == X.value(xs,U.self(check,xs,zs,k)) : S.Value}:
  +want = X.value(xs,U.self(check,xs,zs,k))
  %Equal.sym(Bool,U.strict(check),b,one) : {G.execute(shell(_,A.program(_,xs,zs)),R.input(xs,zs,k,outer),U.policy(check)) == want : S.Value}
  %Equal.sym(S.Policy,U.policy(check),q,two) : {G.execute(shell(b,A.program(b,xs,zs)),R.input(xs,zs,k,outer),_) == want : S.Value}
  ok

def entered(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {G.execute(shell(U.strict(check),A.program(U.strict(check),xs,zs)),R.input(xs,zs,k,outer),U.policy(check)) == X.value(xs,U.self(check,xs,zs,k)) : S.Value}:
  match check:
    case U.Plain{+p}: moded(U.Plain{p},False{},p,xs,zs,k,outer,{==},{==},unchecked(p,xs,zs,k,outer))
    case U.Checked{}: moded(U.Checked{},True{},S.Exact{},xs,zs,k,outer,{==},{==},enforced(xs,zs,k,outer,+ok => H.within(xs,zs,k,outer,ok)))

def direct(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {G.execute(frame(U.strict(check),layout(U.strict(check),1n+S.rows(zs),1n+S.rows(xs)),A.fields(1n+S.rows(xs))),R.input(xs,zs,k,outer),U.policy(check)) ==
   X.value(xs,U.self(check,xs,zs,k)) : S.Value}:
  carried(U.policy(check),frame(U.strict(check),layout(U.strict(check),1n+S.rows(zs),1n+S.rows(xs)),A.fields(1n+S.rows(xs))),shell(U.strict(check),A.program(U.strict(check),xs,zs)),
    R.input(xs,zs,k,outer),X.value(xs,U.self(check,xs,zs,k)),
    spelled(U.strict(check),1n+S.rows(zs),1n+S.rows(xs),A.fields(1n+S.rows(xs))),entered(check,xs,zs,k,outer))

def run(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {G.execute(frame(U.strict(check),G.Expanded{layout(U.strict(check),1n+S.rows(zs),1n+S.rows(xs))},A.fields(1n+S.rows(xs))),R.input(xs,zs,k,outer),U.policy(check)) ==
   X.value(xs,U.self(check,xs,zs,k)) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +tree = layout(U.strict(check),1n+S.rows(zs),n)
  +env = R.input(xs,zs,k,outer)
  Equal.trans(S.Value,G.execute(frame(U.strict(check),G.Expanded{tree},A.fields(n)),env,U.policy(check)),
    G.execute(frame(U.strict(check),tree,A.fields(n)),env,U.policy(check)),X.value(xs,U.self(check,xs,zs,k)),
    unmarked(check,tree,A.fields(n),env),direct(check,xs,zs,k,outer))

# cc_size_class inside a level, compared with class 2.
def size_call(+check: Bool,+d: Nat,+n: Nat,+child: G.Expr) ->
  {T.part(check,d,n,child,T.size()) == G.Call{N.tail_call3(),G.Let{N.tail11(),G.Name{N.tail0()},G.Let{N.tail12(),G.Name{N.tail1()},sized(check,G.Expanded{layout(check,d,n)})}}} : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def heavy(v: S.Value) -> S.Value:
  VV.flow(v,+q => +w => VV.both(VV.eq(S.first(q),2n),w))

def weigh(+xs: U.Rows(),-v: S.Value,+r: D.Reply,same: {v == D.value(xs,r) : S.Value}) -> {heavy(v) == X.value(xs,U.heavy(r)) : S.Value}:
  %Equal.sym(S.Value,v,D.value(xs,r),same) : {heavy(_) == X.value(xs,U.heavy(r)) : S.Value}
  F.weighed(xs,r)

def admitted(+xs: U.Rows(),+v: S.Value,+r: D.Reply,+ok: Bool,go: @+yes: {ok == True{} : Bool} -> {v == D.value(xs,r) : S.Value}) ->
  {heavy(S.choose(S.bit(ok),v,S.Fault{})) == X.value(xs,Bool.pick(X.Reply,ok,U.heavy(r),X.Failed{})) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}: weigh(xs,v,r,go({==}))

def ranked(+tree: G.Expr,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env,+r: D.Reply,
           go: @+yes: {E.allowed(xs,zs,k) == True{} : Bool} -> {G.execute(tree,P.environment(xs,zs,k,outer),S.Exact{}) == D.value(xs,r) : S.Value}) ->
  {heavy(G.execute(sized(True{},G.Expanded{tree}),P.environment(xs,zs,k,outer),S.Exact{})) ==
   X.value(xs,Bool.pick(X.Reply,E.allowed(xs,zs,k),U.heavy(r),X.Failed{})) : S.Value}:
  admitted(xs,G.execute(tree,P.environment(xs,zs,k,outer),S.Exact{}),r,E.allowed(xs,zs,k),go)

def plain(+p: S.Policy,+tree: G.Expr,+env: G.Env,+xs: U.Rows(),+r: D.Reply,done: {G.execute(tree,env,p) == D.value(xs,r) : S.Value}) ->
  {heavy(G.execute(sized(False{},G.Expanded{tree}),env,p)) == X.value(xs,U.heavy(r)) : S.Value}:
  weigh(xs,G.execute(tree,env,p),r,done)

def sizing(+check: U.Mode,+b: Bool,+q: S.Policy,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env,one: {U.strict(check) == b : Bool},two: {U.policy(check) == q : S.Policy},
           ok: {heavy(G.execute(sized(b,G.Expanded{layout(b,1n+S.rows(zs),1n+S.rows(xs))}),P.environment(xs,zs,k,outer),q)) == X.value(xs,U.size(check,xs,zs,k)) : S.Value}) ->
  {heavy(G.execute(sized(U.strict(check),G.Expanded{layout(U.strict(check),1n+S.rows(zs),1n+S.rows(xs))}),P.environment(xs,zs,k,outer),U.policy(check))) == X.value(xs,U.size(check,xs,zs,k)) : S.Value}:
  +want = X.value(xs,U.size(check,xs,zs,k))
  %Equal.sym(Bool,U.strict(check),b,one) :
    {heavy(G.execute(sized(_,G.Expanded{layout(_,1n+S.rows(zs),1n+S.rows(xs))}),P.environment(xs,zs,k,outer),U.policy(check))) == want : S.Value}
  %Equal.sym(S.Policy,U.policy(check),q,two) :
    {heavy(G.execute(sized(b,G.Expanded{layout(b,1n+S.rows(zs),1n+S.rows(xs))}),P.environment(xs,zs,k,outer),_)) == want : S.Value}
  ok

def size_plain(+p: S.Policy,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {heavy(G.execute(sized(False{},G.Expanded{layout(False{},1n+S.rows(zs),1n+S.rows(xs))}),P.environment(xs,zs,k,outer),p)) == X.value(xs,U.size(U.Plain{p},xs,zs,k)) : S.Value}:
  plain(p,Q.tree(1n+S.rows(zs),1n+S.rows(xs)),P.environment(xs,zs,k,outer),xs,X.classify(xs,zs,k,p),
    L.size(1n+S.rows(zs),1n+S.rows(xs),p,xs,zs,k,outer))

def size_checked(+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {heavy(G.execute(sized(True{},G.Expanded{layout(True{},1n+S.rows(zs),1n+S.rows(xs))}),P.environment(xs,zs,k,outer),S.Exact{})) == X.value(xs,U.size(U.Checked{},xs,zs,k)) : S.Value}:
  ranked(B.tree(1n+S.rows(zs),1n+S.rows(xs)),xs,zs,k,outer,X.classify(xs,zs,k,S.Exact{}),+same => J.size(xs,zs,k,outer,same))

def size(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {heavy(G.execute(sized(U.strict(check),G.Expanded{layout(U.strict(check),1n+S.rows(zs),1n+S.rows(xs))}),P.environment(xs,zs,k,outer),U.policy(check))) == X.value(xs,U.size(check,xs,zs,k)) : S.Value}:
  match check:
    case U.Plain{+p}: sizing(U.Plain{p},False{},p,xs,zs,k,outer,{==},{==},size_plain(p,xs,zs,k,outer))
    case U.Checked{}: sizing(U.Checked{},True{},S.Exact{},xs,zs,k,outer,{==},{==},size_checked(xs,zs,k,outer))

# cc_region_width inside a level, tested for zero.
def region_test() -> G.Expr:
  G.RankedRegion{N.tail74(),5n,4n,N.tail75(),S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n},S.Elements{0n,5n,9n,1n,2n,2n,1n},13n,4n,S.WidthColumns{24n,25n,20n,27n}}

def budget(+check: Bool,+tree: G.Expr) -> G.Expr:
  Bool.pick(G.Expr,check,G.If{region_test(),G.Block{G.Expanded{tree}},G.Abort{}},G.Block{G.Expanded{tree}})

def region(+check: Bool,+d: Nat,+n: Nat) -> G.Expr:
  budget(check,RS.tree(check,d,n,d))

def width_call(+check: Bool,+d: Nat,+n: Nat,+child: G.Expr) ->
  {T.part(check,d,n,child,T.width()) ==
   G.Call{N.tail_call10(),G.Let{N.tail74(),G.Name{N.tail0()},G.Let{N.tail75(),G.Widen32{G.Column{G.Member{N.tail0(),4n},G.Pair{G.Name{N.tail54()},G.Integer{10n}}}},region(check,d,n)}}} : G.Expr}:
  match check:
    case True{}: {==}
    case False{}: {==}

def some(v: S.Value) -> S.Value:
  VV.flow(v,+t => +z => VV.both(F.none(S.first(t)),z))

def measured(+xs: U.Rows(),-v: S.Value,+r: W.Reply,same: {v == W.value(xs,r) : S.Value}) -> {some(v) == X.value(xs,U.flip(U.zero(r))) : S.Value}:
  %Equal.sym(S.Value,v,W.value(xs,r),same) : {some(_) == X.value(xs,U.flip(U.zero(r))) : S.Value}
  F.zeroed(xs,r)

def reply(+p: S.Policy,+xs: U.Rows(),+zs: U.Rows(),+k: Nat) -> W.Reply:
  RR.run(S.schedule(1n+S.rows(zs),1n+S.rows(xs)),p,1n,xs,zs,D.At{k},0n)

def spent(+xs: U.Rows(),+v: S.Value,+r: W.Reply,+ok: Bool,go: @+yes: {ok == True{} : Bool} -> {v == W.value(xs,r) : S.Value}) ->
  {some(S.choose(S.bit(ok),v,S.Fault{})) == X.value(xs,U.flip(Bool.pick(X.Reply,ok,U.zero(r),X.Failed{}))) : S.Value}:
  match ok:
    case False{}: {==}
    case True{}: measured(xs,v,r,go({==}))

def budgeted(+tree: G.Expr,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env,+r: W.Reply,
             go: @+yes: {M.allowed(xs,zs,k) == True{} : Bool} ->
               {G.execute(tree,V.input(Y.input(xs,zs),S.word(k),outer),S.Exact{}) == W.value(xs,r) : S.Value}) ->
  {some(G.execute(budget(True{},tree),V.input(Y.input(xs,zs),S.word(k),outer),S.Exact{})) ==
   X.value(xs,U.flip(Bool.pick(X.Reply,M.allowed(xs,zs,k),U.zero(r),X.Failed{}))) : S.Value}:
  spent(xs,G.execute(tree,V.input(Y.input(xs,zs),S.word(k),outer),S.Exact{}),r,M.allowed(xs,zs,k),go)

def unspent(+p: S.Policy,+tree: G.Expr,+env: G.Env,+xs: U.Rows(),+r: W.Reply,done: {G.execute(tree,env,p) == W.value(xs,r) : S.Value}) ->
  {some(G.execute(budget(False{},tree),env,p)) == X.value(xs,U.flip(U.zero(r))) : S.Value}:
  measured(xs,G.execute(tree,env,p),r,done)

# The scan receives its policy under another name. The code and the
# schedule stay opaque while one replaces the other.
def settled(+tree: G.Expr,+env: G.Env,+s: S.Schedule,+p: S.Policy,+q: S.Policy,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,same: {p == q : S.Policy},
            ran: {G.execute(tree,env,p) == W.value(xs,RR.run(s,p,1n,xs,zs,D.At{k},0n)) : S.Value}) ->
  {G.execute(tree,env,q) == W.value(xs,RR.run(s,q,1n,xs,zs,D.At{k},0n)) : S.Value}:
  %same : {G.execute(tree,env,_) == W.value(xs,RR.run(s,_,1n,xs,zs,D.At{k},0n)) : S.Value}
  ran

def scanned(+b: Bool,+p: S.Policy,+q: S.Policy,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env,same: {BB.policy(b,p) == q : S.Policy},
            +ok: V.Need(b,S.schedule(1n+S.rows(zs),1n+S.rows(xs)),1n,xs,zs,D.At{k})) ->
  {G.execute(RS.tree(b,1n+S.rows(zs),1n+S.rows(xs),1n+S.rows(zs)),V.input(Y.input(xs,zs),S.word(k),outer),q) == W.value(xs,reply(q,xs,zs,k)) : S.Value}:
  settled(RS.tree(b,1n+S.rows(zs),1n+S.rows(xs),1n+S.rows(zs)),V.input(Y.input(xs,zs),S.word(k),outer),
    S.schedule(1n+S.rows(zs),1n+S.rows(xs)),BB.policy(b,p),q,xs,zs,k,same,RS.execute(b,p,xs,zs,k,outer,ok))

def widening(+check: U.Mode,+b: Bool,+q: S.Policy,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env,one: {U.strict(check) == b : Bool},two: {U.policy(check) == q : S.Policy},
             ok: {some(G.execute(region(b,1n+S.rows(zs),1n+S.rows(xs)),V.input(Y.input(xs,zs),S.word(k),outer),q)) == X.value(xs,U.flip(U.width(check,xs,zs,k))) : S.Value}) ->
  {some(G.execute(region(U.strict(check),1n+S.rows(zs),1n+S.rows(xs)),V.input(Y.input(xs,zs),S.word(k),outer),U.policy(check))) == X.value(xs,U.flip(U.width(check,xs,zs,k))) : S.Value}:
  +want = X.value(xs,U.flip(U.width(check,xs,zs,k)))
  %Equal.sym(Bool,U.strict(check),b,one) :
    {some(G.execute(region(_,1n+S.rows(zs),1n+S.rows(xs)),V.input(Y.input(xs,zs),S.word(k),outer),U.policy(check))) == want : S.Value}
  %Equal.sym(S.Policy,U.policy(check),q,two) :
    {some(G.execute(region(b,1n+S.rows(zs),1n+S.rows(xs)),V.input(Y.input(xs,zs),S.word(k),outer),_)) == want : S.Value}
  ok

def width_plain(+p: S.Policy,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {some(G.execute(region(False{},1n+S.rows(zs),1n+S.rows(xs)),V.input(Y.input(xs,zs),S.word(k),outer),p)) == X.value(xs,U.flip(U.width(U.Plain{p},xs,zs,k))) : S.Value}:
  unspent(p,RS.tree(False{},1n+S.rows(zs),1n+S.rows(xs),1n+S.rows(zs)),V.input(Y.input(xs,zs),S.word(k),outer),xs,reply(p,xs,zs,k),
    scanned(False{},p,p,xs,zs,k,outer,{==},{==}))

def width_checked(+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {some(G.execute(region(True{},1n+S.rows(zs),1n+S.rows(xs)),V.input(Y.input(xs,zs),S.word(k),outer),S.Exact{})) == X.value(xs,U.flip(U.width(U.Checked{},xs,zs,k))) : S.Value}:
  budgeted(RS.tree(True{},1n+S.rows(zs),1n+S.rows(xs),1n+S.rows(zs)),xs,zs,k,outer,reply(S.Exact{},xs,zs,k),+same =>
    scanned(True{},S.Exact{},S.Exact{},xs,zs,k,outer,{==},O.left(M.valid(S.schedule(1n+S.rows(zs),1n+S.rows(xs)),1n,xs,zs,D.At{k}),
      S.region_budget(E.shape(),13n,4n,M.memo(),xs,zs,k),same)))

def width(+check: U.Mode,+xs: U.Rows(),+zs: U.Rows(),+k: Nat,+outer: G.Env) ->
  {some(G.execute(region(U.strict(check),1n+S.rows(zs),1n+S.rows(xs)),V.input(Y.input(xs,zs),S.word(k),outer),U.policy(check))) ==
   X.value(xs,U.flip(U.width(check,xs,zs,k))) : S.Value}:
  match check:
    case U.Plain{+p}: widening(U.Plain{p},False{},p,xs,zs,k,outer,{==},{==},width_plain(p,xs,zs,k,outer))
    case U.Checked{}: widening(U.Checked{},True{},S.Exact{},xs,zs,k,outer,{==},{==},width_checked(xs,zs,k,outer))
