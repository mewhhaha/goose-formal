import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Cursor32.bend as D
import ./LinkedGuard.bend as K
import ./BINDINGS.bend as B
import ./NestModel.bend as N
import ./NestSource.bend as Q
import ./NestTotal.bend as T
import ./Threshold.bend as J
import ./Positive.bend as P
import ./Residue.bend as R
import ./SignedOrder.bend as O
import ./Bounds.bend as A

# The search with its entry condition checked before each nested call.
def before() -> G.Expr:
  G.Binary{S.And{},G.Not{G.Binary{S.SignedLt{},G.Name{B.v3()},G.Integer{0n}}},G.Binary{S.And{},
    G.Binary{S.Or{},G.Binary{S.SignedLt{},G.Name{B.v1()},G.Integer{0n}},G.Binary{S.Lt{},G.Name{B.v1()},G.Length{G.Member{B.v0(),4n}}}},
    G.ChildLists{B.v0(),4n,4n,6n,[7n,8n,9n]}}}

def checked(child: G.Expr) -> G.Expr:
  G.If{before(),child,G.Abort{}}

def code(plan: S.Schedule) -> G.Expr:
  match plan:
    case S.Query{S.Visit{sub,rest}}: G.Block{Q.around(Q.body(B.tree()),code(rest))}
    case S.Visit{sub,rest}: Q.round(Q.loop(Q.body(B.tree())),checked(code(sub)),code(rest))
    case _: G.Abort{}

def visits(n: Nat, +plan: S.Schedule, +child: G.Expr, +ok: {checked(code(plan)) == child : G.Expr}) ->
  {code(S.passes(n,plan)) == Q.walk(child,n) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %ok : {Q.round(Q.loop(Q.body(B.tree())),checked(code(plan)),code(S.passes(k,plan))) == Q.round(Q.loop(Q.body(B.tree())),_,Q.walk(child,k)) : G.Expr}
      %visits(k,plan,child,ok) : {Q.round(Q.loop(Q.body(B.tree())),checked(code(plan)),code(S.passes(k,plan))) == Q.round(Q.loop(Q.body(B.tree())),checked(code(plan)),_) : G.Expr}
      {==}

def tree(n: Nat, +links: Nat) -> G.Expr:
  G.descend(n,links,Q.body(B.guarded()))

def schedule(n: Nat, +links: Nat) -> {code(S.schedule(n,1n+links)) == tree(n,links) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +sub = S.schedule(k,1n+links)
      +child = checked(tree(k,links))
      %Equal.sym(G.Expr,G.walk(links,B.v5(),Q.test(),G.plug(Q.stop(),links,child),Q.found(),Q.step(),G.plug(Q.finish(),links,child)),Q.walk(child,links),Q.rolled(links,links,child)) :
        {G.Block{Q.around(Q.body(B.tree()),code(S.passes(links,sub)))} == G.Block{Q.around(Q.body(B.tree()),_)} : G.Expr}
      %visits(links,sub,child,%schedule(k,links) : {checked(code(sub)) == checked(_) : G.Expr} {==}) :
        {G.Block{Q.around(Q.body(B.tree()),code(S.passes(links,sub)))} == G.Block{Q.around(Q.body(B.tree()),_)} : G.Expr}
      {==}

def exact() -> S.Policy:
  S.Exact{}

# The condition over the values of its three names.
def asked(v0: S.Value, v1: S.Value, v3: S.Value) -> S.Value:
  +v0 = v0
  +v1 = v1
  S.binary(S.And{},S.Exact{},S.invert(S.binary(S.SignedLt{},S.Exact{},v3,S.word(0n))),S.binary(S.And{},S.Exact{},
    S.binary(S.Or{},S.Exact{},S.binary(S.SignedLt{},S.Exact{},v1,S.word(0n)),S.binary(S.Lt{},S.Exact{},v1,S.length(S.member(v0,4n)))),
    S.child_lists(S.member(v0,4n),4n,6n,[7n,8n,9n])))

def conditions(low: Bool, link: Bool, +inside: Bool, all: Bool, sign: {low == False{} : Bool}, root: {Bool.or(link,inside) == True{} : Bool}, ok: {all == True{} : Bool}) ->
  {S.binary(S.And{},S.Exact{},S.bit(Bool.not(low)),S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(link),S.bit(inside)),S.bit(all))) == S.bit(True{}) : S.Value}:
  match low link inside all:
    case True{} _ _ _: T.impossible({S.bit(False{}) == S.bit(True{}) : S.Value},Equal.sym(Bool,True{},False{},sign))
    case False{} _ _ False{}: T.impossible({S.binary(S.And{},S.Exact{},S.bit(True{}),S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(link),S.bit(inside)),S.bit(False{}))) == S.bit(True{}) : S.Value},ok)
    case False{} False{} False{} True{}: T.impossible({S.bit(False{}) == S.bit(True{}) : S.Value},root)
    case False{} False{} True{} True{}: {==}
    case False{} True{} _ True{}: {==}

def off(b: Bool, no: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: T.impossible({True{} == False{} : Bool},no)

def never(+d: Nat) -> {Cmp.is_lt(Nat.cmp(d,0n)) == False{} : Bool}:
  match d:
    case 0n: {==}
    case 1n+ +e: {==}

def least(+top: Bool, +d: Nat, sign: {top == False{} : Bool}) -> {Cmp.is_lt(Z.order(top,False{},d,0n)) == False{} : Bool}:
  %Equal.sym(Bool,top,False{},sign) : {Cmp.is_lt(Z.order(_,False{},d,0n)) == False{} : Bool}
  never(d)

# A depth below the cutoff is not negative.
def natural(+k: Nat, +d: Nat, wide: Z.Below(129n,Z.weight(k)), inside: Z.Below(d,130n)) -> {Z.high(k,d) == False{} : Bool}:
  off(Z.high(k,d),%Equal.sym(Bool,Bool.not(Z.high(k,d)),Nat.is_lt(d,Z.weight(k)),Z.within(k,d)) : {_ == True{} : Bool}
    %Equal.sym(Cmp,Nat.cmp(d,Z.weight(k)),LT{},O.less(d,Z.weight(k),J.grow(d,130n,Z.weight(k),inside,wide))) : {Cmp.is_lt(_) == True{} : Bool} {==})

def shallow(+d: Nat, inside: {Nat.is_lt(d,130n) == True{} : Bool}) -> {Cmp.is_lt(Z.compare(d,0n)) == False{} : Bool}:
  least(Z.high(63n,d),d,natural(63n,d,P.widen(55n,8n,129n,Unit{}),R.below(d,130n,%Equal.sym(Bool,Nat.is_lt(d,130n),True{},inside) : A.Truth(_) Unit{})))

def admitted(+env: G.Env, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +i: Nat, +d: Nat,
             h0: {G.lookup(env,B.v0()) == N.table(o,xs) : S.Value}, h1: {G.lookup(env,B.v1()) == S.word(i) : S.Value}, h3: {G.lookup(env,B.v3()) == S.word(d) : S.Value},
             root: T.Root(i,xs), all: {T.family(xs) == True{} : Bool}, inside: {Nat.is_lt(d,130n) == True{} : Bool}) ->
  {G.execute(before(),env,S.Exact{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(S.Value,G.lookup(env,B.v0()),N.table(o,xs),h0) : {asked(_,G.lookup(env,B.v1()),G.lookup(env,B.v3())) == S.bit(True{}) : S.Value}
  %Equal.sym(S.Value,G.lookup(env,B.v1()),S.word(i),h1) : {asked(N.table(o,xs),_,G.lookup(env,B.v3())) == S.bit(True{}) : S.Value}
  %Equal.sym(S.Value,G.lookup(env,B.v3()),S.word(d),h3) : {asked(N.table(o,xs),S.word(i),_) == S.bit(True{}) : S.Value}
  conditions(Cmp.is_lt(Z.compare(d,0n)),Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),T.family(xs),shallow(d,inside),root,all)

def entered(+plan: S.Schedule, +env: G.Env) -> S.Value:
  S.seq(G.lookup(env,B.v0()),S.seq(G.lookup(env,B.v1()),S.seq(G.lookup(env,B.v2()),S.seq(G.lookup(env,B.v3()),
    G.execute(checked(code(plan)),env,S.Exact{})))))

def same(+plan: S.Schedule, +env: G.Env, yes: {G.execute(before(),env,S.Exact{}) == S.bit(True{}) : S.Value},
         ok: {G.execute(code(plan),env,S.Exact{}) == G.execute(Q.code(plan),env,S.Exact{}) : S.Value}) ->
  {entered(plan,env) == Q.entered(plan,env,S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.execute(before(),env,S.Exact{}),S.bit(True{}),yes) :
    {S.seq(G.lookup(env,B.v0()),S.seq(G.lookup(env,B.v1()),S.seq(G.lookup(env,B.v2()),S.seq(G.lookup(env,B.v3()),
      S.choose(_,G.execute(code(plan),env,S.Exact{}),S.Fault{}))))) == Q.entered(plan,env,S.Exact{}) : S.Value}
  %Equal.sym(S.Value,G.execute(code(plan),env,S.Exact{}),G.execute(Q.code(plan),env,S.Exact{}),ok) :
    {S.seq(G.lookup(env,B.v0()),S.seq(G.lookup(env,B.v1()),S.seq(G.lookup(env,B.v2()),S.seq(G.lookup(env,B.v3()),_)))) == Q.entered(plan,env,S.Exact{}) : S.Value}
  {==}

def one(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env) ->
  {G.execute(code(S.Visit{sub,rest}),env,S.Exact{}) ==
   Q.shown(env,entered(sub,Q.side(env,S.Exact{})),entered(sub,Q.child(env,S.Exact{},7n)),entered(sub,Q.child(env,S.Exact{},8n)),
     entered(sub,Q.child(env,S.Exact{},9n)),G.execute(code(rest),Q.moved(env),S.Exact{})) : S.Value}:
  {==}

def query(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env) ->
  {G.execute(code(S.Query{S.Visit{sub,rest}}),env,S.Exact{}) == Q.first(env,G.execute(code(rest),Q.opened(env),S.Exact{})) : S.Value}:
  {==}

def plain(+sub: S.Schedule, +rest: S.Schedule, +env: G.Env) ->
  {G.execute(Q.code(S.Query{S.Visit{sub,rest}}),env,S.Exact{}) == Q.first(env,G.execute(Q.code(rest),Q.opened(env),S.Exact{})) : S.Value}:
  {==}

def opening(v4: S.Value, v2: S.Value, next: S.Value) -> S.Value:
  +v4 = v4
  S.seq(v4,S.choose(N.either(N.either(N.kind(v4,3n),N.kind(v4,43n)),N.kind(v4,1n)),S.bit(False{}),
    S.choose(N.both(N.kind(v4,10n),S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v4,11n)),v2)),S.bit(True{}),S.seq(S.member(v4,4n),next))))

def start(v0: S.Value, v1: S.Value, v2: S.Value, v3: S.Value, next: S.Value) -> S.Value:
  +v1 = v1
  S.choose(N.either(S.binary(S.SignedLt{},S.Exact{},v1,S.word(0n)),S.binary(S.SignedGt{},S.Exact{},v3,S.word(128n))),S.bit(False{}),
    opening(S.apply(~S.index,S.member(v0,4n),v1),v2,next))

# The walk of a call runs only for a node in the table above the cutoff.
def started(low: Bool, +deep: Bool, +inside: Bool, +r: List<&2,Nat>, +v2: S.Value, +a: S.Value, +b: S.Value,
            go: @no: {deep == False{} : Bool} -> @yes: {inside == True{} : Bool} -> {a == b : S.Value}) ->
  {S.choose(N.either(S.bit(low),S.bit(deep)),S.bit(False{}),opening(S.within(inside,S.Good{S.Row{r}}),v2,a)) ==
   S.choose(N.either(S.bit(low),S.bit(deep)),S.bit(False{}),opening(S.within(inside,S.Good{S.Row{r}}),v2,b)) : S.Value}:
  match low deep inside:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}:
      %go({==},{==}) : {opening(S.Good{S.Row{r}},v2,a) == opening(S.Good{S.Row{r}},v2,_) : S.Value}
      {==}

def first(+env: G.Env, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +i: Nat, +d: Nat, +a: S.Value, +b: S.Value,
          h0: {G.lookup(env,B.v0()) == N.table(o,xs) : S.Value}, h1: {G.lookup(env,B.v1()) == S.word(i) : S.Value}, h3: {G.lookup(env,B.v3()) == S.word(d) : S.Value},
          go: @no: {T.cut(d) == False{} : Bool} -> @yes: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} -> {a == b : S.Value}) ->
  {Q.first(env,a) == Q.first(env,b) : S.Value}:
  +v2 = G.lookup(env,B.v2())
  %Equal.sym(S.Value,G.lookup(env,B.v0()),N.table(o,xs),h0) : {start(_,G.lookup(env,B.v1()),v2,G.lookup(env,B.v3()),a) == start(_,G.lookup(env,B.v1()),v2,G.lookup(env,B.v3()),b) : S.Value}
  %Equal.sym(S.Value,G.lookup(env,B.v1()),S.word(i),h1) : {start(N.table(o,xs),_,v2,G.lookup(env,B.v3()),a) == start(N.table(o,xs),_,v2,G.lookup(env,B.v3()),b) : S.Value}
  %Equal.sym(S.Value,G.lookup(env,B.v3()),S.word(d),h3) : {start(N.table(o,xs),S.word(i),v2,_,a) == start(N.table(o,xs),S.word(i),v2,_,b) : S.Value}
  started(Cmp.is_lt(Z.compare(i,0n)),T.cut(d),Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i),v2,a,b,go)

def visit(v0: S.Value, v2: S.Value, v4: S.Value, v5: S.Value, s: S.Value, a: S.Value, b: S.Value, c: S.Value, next: S.Value) -> S.Value:
  +v0 = v0
  +v5 = v5
  S.choose(S.binary(S.SignedGe32{},S.Exact{},v5,S.word(0n)),
    S.choose(S.choose(N.both(S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.widen32(v5),S.word(11n)))),v2),
      N.kind(v4,10n)),S.bit(True{}),s),S.bit(True{}),S.seq(S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.widen32(v5),S.word(6n))),next)),
    N.either(N.either(a,b),c))

def further(v0: S.Value, v2: S.Value, v4: S.Value, c: Nat, s: S.Value, n: S.Value) -> S.Value:
  +v0 = v0
  +c = c
  S.choose(S.choose(N.both(S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.widen32(S.word(c)),S.word(11n)))),v2),
    N.kind(v4,10n)),S.bit(True{}),s),S.bit(True{}),S.seq(S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.widen32(S.word(c)),S.word(6n))),n))

def both(+v0: S.Value, +v2: S.Value, +v4: S.Value, +c: Nat, +s: S.Value, +s2: S.Value, +n: S.Value, +n2: S.Value, ok: {s == s2 : S.Value} & {n == n2 : S.Value}) ->
  {further(v0,v2,v4,c,s,n) == further(v0,v2,v4,c,s2,n2) : S.Value}:
  (p,q) = ok
  %p : {further(v0,v2,v4,c,s,n) == further(v0,v2,v4,c,_,n2) : S.Value}
  %q : {further(v0,v2,v4,c,s,n) == further(v0,v2,v4,c,s,_) : S.Value}
  {==}

# Only a cursor that is not negative reads its row and goes on.
def turned(+more: Cmp, +v0: S.Value, +v2: S.Value, +v4: S.Value, +c: Nat, +t: S.Value, +s: S.Value, +s2: S.Value, +n: S.Value, +n2: S.Value,
           go: @yes: {Cmp.is_lt(more) == False{} : Bool} -> {s == s2 : S.Value} & {n == n2 : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(more)),further(v0,v2,v4,c,s,n),t) == S.choose(S.bit(Cmp.is_ge(more)),further(v0,v2,v4,c,s2,n2),t) : S.Value}:
  match more:
    case LT{}: {==}
    case EQ{}: both(v0,v2,v4,c,s,s2,n,n2,go({==}))
    case GT{}: both(v0,v2,v4,c,s,s2,n,n2,go({==}))

def turn(+env: G.Env, +c: Nat, +s: S.Value, +s2: S.Value, +a: S.Value, +a2: S.Value, +b: S.Value, +b2: S.Value, +e: S.Value, +e2: S.Value, +n: S.Value, +n2: S.Value,
         h5: {G.lookup(env,B.v5()) == S.word(c) : S.Value}, pa: {a == a2 : S.Value}, pb: {b == b2 : S.Value}, pe: {e == e2 : S.Value},
         go: @yes: {Cmp.is_lt(Z.compare32(c,0n)) == False{} : Bool} -> {s == s2 : S.Value} & {n == n2 : S.Value}) ->
  {Q.shown(env,s,a,b,e,n) == Q.shown(env,s2,a2,b2,e2,n2) : S.Value}:
  +v0 = G.lookup(env,B.v0())
  +v2 = G.lookup(env,B.v2())
  +v4 = G.lookup(env,B.v4())
  %pa : {Q.shown(env,s,a,b,e,n) == Q.shown(env,s2,_,b2,e2,n2) : S.Value}
  %pb : {Q.shown(env,s,a,b,e,n) == Q.shown(env,s2,a,_,e2,n2) : S.Value}
  %pe : {Q.shown(env,s,a,b,e,n) == Q.shown(env,s2,a,b,_,n2) : S.Value}
  %Equal.sym(S.Value,G.lookup(env,B.v5()),S.word(c),h5) : {visit(v0,v2,v4,_,s,a,b,e,n) == visit(v0,v2,v4,_,s2,a,b,e,n2) : S.Value}
  turned(Z.compare32(c,0n),v0,v2,v4,c,N.either(N.either(a,b),e),s,s2,n,n2,go)

def added(+ok: Bool, +e: Nat, +d: Nat, p: {ok == True{} : Bool}, q: {e == 1n+d : Nat}) -> {S.checked(ok,e) == S.word(1n+d) : S.Value}:
  %Equal.sym(Bool,ok,True{},p) : {S.checked(_,e) == S.word(1n+d) : S.Value}
  %q : {S.word(e) == S.word(_) : S.Value}
  {==}

# What the names of the next step hold.
def lower(+v: S.Value, +d: Nat, h: {v == S.word(d) : S.Value}, +inside: {Nat.is_lt(d,129n) == True{} : Bool}) ->
  {S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n)) == S.word(1n+d) : S.Value}:
  %Equal.sym(S.Value,v,S.word(d),h) : {S.calculate(S.Plus{},False{},S.Exact{},_,S.word(1n)) == S.word(1n+d) : S.Value}
  added(S.safe(S.Plus{},63n,d,1n),S.sum(64n,d,1n),d,T.fits(d,T.weaker(d,129n,inside),T.above(d,inside)),T.deeper(d,T.weaker(d,129n,inside)))

def link(+v: S.Value, +c: Nat, h: {v == S.word(c) : S.Value}) -> {S.widen32(v) == S.word(D.wide(c)) : S.Value}:
  %Equal.sym(S.Value,v,S.word(c),h) : {S.widen32(_) == S.word(D.wide(c)) : S.Value}
  {==}

def child(+v: S.Value, +r: List<&2,Nat>, +k: Nat, h: {v == S.Good{S.Row{r}} : S.Value}) -> {S.widen32(S.member(v,k)) == S.word(D.wide(S.cell(r,k))) : S.Value}:
  %Equal.sym(S.Value,v,S.Good{S.Row{r}},h) : {S.widen32(S.member(_,k)) == S.word(D.wide(S.cell(r,k))) : S.Value}
  {==}

def row(+v0: S.Value, +v1: S.Value, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +i: Nat, h0: {v0 == N.table(o,xs) : S.Value}, h1: {v1 == S.word(i) : S.Value},
        yes: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) -> {S.apply(~S.index,S.member(v0,4n),v1) == S.Good{S.Row{S.row_at(xs,i)}} : S.Value}:
  %Equal.sym(S.Value,v0,N.table(o,xs),h0) : {S.apply(~S.index,S.member(_,4n),v1) == S.Good{S.Row{S.row_at(xs,i)}} : S.Value}
  %Equal.sym(S.Value,v1,S.word(i),h1) : {S.apply(~S.index,S.table(xs),_) == S.Good{S.Row{S.row_at(xs,i)}} : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},yes) : {S.within(_,S.Good{S.Row{S.row_at(xs,i)}}) == S.Good{S.Row{S.row_at(xs,i)}} : S.Value}
  {==}

def cell(+v: S.Value, +r: List<&2,Nat>, h: {v == S.Good{S.Row{r}} : S.Value}) -> {S.member(v,4n) == S.word(S.cell(r,4n)) : S.Value}:
  %Equal.sym(S.Value,v,S.Good{S.Row{r}},h) : {S.member(_,4n) == S.word(S.cell(r,4n)) : S.Value}
  {==}

def further_link(+v0: S.Value, +v5: S.Value, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +c: Nat, h0: {v0 == N.table(o,xs) : S.Value}, h5: {v5 == S.word(c) : S.Value},
        yes: {Nat.is_lt(D.wide(c),S.rows(xs)) == True{} : Bool}) ->
  {S.apply(~S.column,S.member(v0,4n),S.apply(~S.pair,S.widen32(v5),S.word(6n))) == S.word(S.cell(S.row_at(xs,D.wide(c)),6n)) : S.Value}:
  +out = S.word(S.cell(S.row_at(xs,D.wide(c)),6n))
  %Equal.sym(S.Value,v0,N.table(o,xs),h0) : {S.apply(~S.column,S.member(_,4n),S.apply(~S.pair,S.widen32(v5),S.word(6n))) == out : S.Value}
  %Equal.sym(S.Value,v5,S.word(c),h5) : {S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.widen32(_),S.word(6n))) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(D.wide(c),S.rows(xs)),True{},yes) : {S.within(_,out) == out : S.Value}
  {==}

def plan(n: Nat, +xs: List<&2,List<&2,Nat>>) -> S.Schedule:
  S.schedule(n,2n+S.rows(xs))

def Agree(+plan: S.Schedule, +env: G.Env) -> Type:
  {G.execute(code(plan),env,S.Exact{}) == G.execute(Q.code(plan),env,S.Exact{}) : S.Value}

def deeper(+env: G.Env, +v: S.Value) -> G.Env:
  Q.bound(v,env,S.Exact{})

# A call to a listed node, once its walk is known to agree.
def called(+m: Nat, +env: G.Env, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +i: Nat, +d: Nat,
           +h0: {G.lookup(env,B.v0()) == N.table(o,xs) : S.Value}, +h1: {G.lookup(env,B.v1()) == S.word(i) : S.Value}, +h3: {G.lookup(env,B.v3()) == S.word(d) : S.Value},
           go: @no: {T.cut(d) == False{} : Bool} -> @yes: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} -> Agree(S.passes(1n+S.rows(xs),plan(m,xs)),Q.opened(env))) ->
  Agree(plan(1n+m,xs),env):
  +rest = S.passes(1n+S.rows(xs),plan(m,xs))
  first(env,o,xs,i,d,G.execute(code(rest),Q.opened(env),S.Exact{}),G.execute(Q.code(rest),Q.opened(env),S.Exact{}),h0,h1,h3,go)

def step(+n: Nat, +env: G.Env, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +i: Nat, +d: Nat, +v: S.Value,
         +h0: {G.lookup(env,B.v0()) == N.table(o,xs) : S.Value}, +h1: {v == S.word(i) : S.Value}, +h3: {G.lookup(env,B.v3()) == S.word(d) : S.Value},
         +all: {T.family(xs) == True{} : Bool}, +inside: {Nat.is_lt(d,129n) == True{} : Bool}, root: T.Root(i,xs), ok: Agree(plan(n,xs),deeper(env,v))) ->
  {entered(plan(n,xs),deeper(env,v)) == Q.entered(plan(n,xs),deeper(env,v),S.Exact{}) : S.Value}:
  same(plan(n,xs),deeper(env,v),admitted(deeper(env,v),o,xs,i,1n+d,h0,h1,lower(G.lookup(env,B.v3()),d,h3,inside),root,all,inside),ok)

def rest(low: Bool, +more: Bool, no: {low == False{} : Bool}, ok: {Bool.or(low,more) == True{} : Bool}) -> {more == True{} : Bool}:
  match low:
    case True{}: T.impossible({more == True{} : Bool},Equal.sym(Bool,True{},False{},no))
    case False{}: ok

def right2(+a: Bool, +b: Bool, +c: Bool, ok: {Bool.and(a,Bool.and(b,Bool.and(c,True{}))) == True{} : Bool}) -> {Bool.and(b,Bool.and(c,True{})) == True{} : Bool}:
  T.right(a,Bool.and(b,Bool.and(c,True{})),ok)

# A cursor that is not negative names a row, and the list goes on.
def onward(+c: Nat, +more: Bool, no: {Cmp.is_lt(Z.compare32(c,0n)) == False{} : Bool}, ok: {Bool.or(Cmp.is_lt(Z.compare(D.wide(c),0n)),more) == True{} : Bool}) ->
  {more == True{} : Bool}:
  rest(Cmp.is_lt(Z.compare(D.wide(c),0n)),more,%K.zero(c) : {Cmp.is_lt(_) == False{} : Bool} no,ok)

def joined(+n: Nat, +j: Nat, +env: G.Env, +xs: List<&2,List<&2,Nat>>, +c: Nat, h5: {G.lookup(env,B.v5()) == S.word(c) : S.Value},
           a: {entered(plan(n,xs),Q.child(env,S.Exact{},7n)) == Q.entered(plan(n,xs),Q.child(env,S.Exact{},7n),S.Exact{}) : S.Value},
           b: {entered(plan(n,xs),Q.child(env,S.Exact{},8n)) == Q.entered(plan(n,xs),Q.child(env,S.Exact{},8n),S.Exact{}) : S.Value},
           e: {entered(plan(n,xs),Q.child(env,S.Exact{},9n)) == Q.entered(plan(n,xs),Q.child(env,S.Exact{},9n),S.Exact{}) : S.Value},
           go: @yes: {Cmp.is_lt(Z.compare32(c,0n)) == False{} : Bool} ->
             {entered(plan(n,xs),Q.side(env,S.Exact{})) == Q.entered(plan(n,xs),Q.side(env,S.Exact{}),S.Exact{}) : S.Value} & Agree(S.passes(j,plan(n,xs)),Q.moved(env))) ->
  Agree(S.Visit{plan(n,xs),S.passes(j,plan(n,xs))},env):
  +sub = plan(n,xs)
  +rest = S.passes(j,sub)
  +p : S.Policy = S.Exact{}
  %Equal.sym(S.Value,G.execute(Q.code(S.Visit{sub,rest}),env,p),Q.shown(env,Q.entered(sub,Q.side(env,p),p),Q.entered(sub,Q.child(env,p,7n),p),Q.entered(sub,Q.child(env,p,8n),p),
      Q.entered(sub,Q.child(env,p,9n),p),G.execute(Q.code(rest),Q.moved(env),p)),Q.one(sub,rest,env,p)) : {G.execute(code(S.Visit{sub,rest}),env,p) == _ : S.Value}
  %Equal.sym(S.Value,G.execute(code(S.Visit{sub,rest}),env,p),Q.shown(env,entered(sub,Q.side(env,p)),entered(sub,Q.child(env,p,7n)),entered(sub,Q.child(env,p,8n)),
      entered(sub,Q.child(env,p,9n)),G.execute(code(rest),Q.moved(env),p)),one(sub,rest,env)) :
    {_ == Q.shown(env,Q.entered(sub,Q.side(env,p),p),Q.entered(sub,Q.child(env,p,7n),p),Q.entered(sub,Q.child(env,p,8n),p),
      Q.entered(sub,Q.child(env,p,9n),p),G.execute(Q.code(rest),Q.moved(env),p)) : S.Value}
  turn(env,c,entered(sub,Q.side(env,p)),Q.entered(sub,Q.side(env,p),p),entered(sub,Q.child(env,p,7n)),Q.entered(sub,Q.child(env,p,7n),p),
    entered(sub,Q.child(env,p,8n)),Q.entered(sub,Q.child(env,p,8n),p),entered(sub,Q.child(env,p,9n)),Q.entered(sub,Q.child(env,p,9n),p),
    G.execute(code(rest),Q.moved(env),p),G.execute(Q.code(rest),Q.moved(env),p),h5,a,b,e,go)

def Chain(k: Nat, +xs: List<&2,List<&2,Nat>>, +ids: List<&2,Nat>, +c: Nat) -> Data:
  {S.acyclic(k,xs,6n,True{},S.Always{},ids,D.wide(c)) == True{} : Bool}

def seen(+xs: List<&2,List<&2,Nat>>, +j: Nat, +ids: List<&2,Nat>, +c: Nat) -> Bool:
  +w = D.wide(c)
  Bool.and(Bool.not(S.seen(ids,w)),S.acyclic(j,xs,6n,True{},S.Always{},w <> ids,D.wide(S.cell(S.row_at(xs,w),6n))))

def paired(+n: Nat, +j: Nat, +env: G.Env, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +d: Nat, +c: Nat, +ids: List<&2,Nat>,
           +h0: {G.lookup(env,B.v0()) == N.table(o,xs) : S.Value}, +h3: {G.lookup(env,B.v3()) == S.word(d) : S.Value}, +h5: {G.lookup(env,B.v5()) == S.word(c) : S.Value},
           +all: {T.family(xs) == True{} : Bool}, +inside: {Nat.is_lt(d,129n) == True{} : Bool},
           +ok: {Bool.and(Nat.is_lt(D.wide(c),S.rows(xs)),seen(xs,j,ids,c)) == True{} : Bool}, s: Agree(plan(n,xs),Q.side(env,S.Exact{})),
           go: @in: {Nat.is_lt(D.wide(c),S.rows(xs)) == True{} : Bool} -> @more: Chain(j,xs,D.wide(c) <> ids,S.cell(S.row_at(xs,D.wide(c)),6n)) -> Agree(S.passes(j,plan(n,xs)),Q.moved(env))) ->
  {entered(plan(n,xs),Q.side(env,S.Exact{})) == Q.entered(plan(n,xs),Q.side(env,S.Exact{}),S.Exact{}) : S.Value} & Agree(S.passes(j,plan(n,xs)),Q.moved(env)):
  +w = D.wide(c)
  +in = Nat.is_lt(w,S.rows(xs))
  (step(n,env,o,xs,w,d,S.widen32(G.lookup(env,B.v5())),h0,link(G.lookup(env,B.v5()),c,h5),h3,all,inside,
     T.reach(Cmp.is_lt(Z.compare(w,0n)),in,T.left(in,seen(xs,j,ids,c),ok)),s),
   go(T.left(in,seen(xs,j,ids,c),ok),T.right(Bool.not(S.seen(ids,w)),S.acyclic(j,xs,6n,True{},S.Always{},w <> ids,D.wide(S.cell(S.row_at(xs,w),6n))),T.right(in,seen(xs,j,ids,c),ok))))

# One visit of the walk, once its calls and the next visit agree.
def visited(+n: Nat, +j: Nat, +env: G.Env, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +d: Nat, +c: Nat, +r: List<&2,Nat>, +ids: List<&2,Nat>,
            +h0: {G.lookup(env,B.v0()) == N.table(o,xs) : S.Value}, +h3: {G.lookup(env,B.v3()) == S.word(d) : S.Value},
            +h4: {G.lookup(env,B.v4()) == S.Good{S.Row{r}} : S.Value}, +h5: {G.lookup(env,B.v5()) == S.word(c) : S.Value},
            +all: {T.family(xs) == True{} : Bool}, +chain: Chain(1n+j,xs,ids,c),
            +kids: {T.named(r,S.rows(xs)) == True{} : Bool}, +inside: {Nat.is_lt(d,129n) == True{} : Bool},
            a: Agree(plan(n,xs),Q.child(env,S.Exact{},7n)), b: Agree(plan(n,xs),Q.child(env,S.Exact{},8n)), e: Agree(plan(n,xs),Q.child(env,S.Exact{},9n)),
            s: Agree(plan(n,xs),Q.side(env,S.Exact{})),
            go: @in: {Nat.is_lt(D.wide(c),S.rows(xs)) == True{} : Bool} -> @more: Chain(j,xs,D.wide(c) <> ids,S.cell(S.row_at(xs,D.wide(c)),6n)) -> Agree(S.passes(j,plan(n,xs)),Q.moved(env))) ->
  Agree(S.passes(1n+j,plan(n,xs)),env):
  +w = D.wide(c)
  +n1 = S.rows(xs)
  +k7 = S.optional_link(D.wide(S.cell(r,7n)),n1)
  +k8 = S.optional_link(D.wide(S.cell(r,8n)),n1)
  +k9 = S.optional_link(D.wide(S.cell(r,9n)),n1)
  +rest = right2(k7,k8,k9,kids)
  +v5 = G.lookup(env,B.v5())
  +v4 = G.lookup(env,B.v4())
  joined(n,j,env,xs,c,h5,
    step(n,env,o,xs,D.wide(S.cell(r,7n)),d,S.widen32(S.member(v4,7n)),h0,child(v4,r,7n,h4),h3,all,inside,T.left(k7,Bool.and(k8,Bool.and(k9,True{})),kids),a),
    step(n,env,o,xs,D.wide(S.cell(r,8n)),d,S.widen32(S.member(v4,8n)),h0,child(v4,r,8n,h4),h3,all,inside,T.left(k8,Bool.and(k9,True{}),rest),b),
    step(n,env,o,xs,D.wide(S.cell(r,9n)),d,S.widen32(S.member(v4,9n)),h0,child(v4,r,9n,h4),h3,all,inside,T.left(k9,True{},T.right(k8,Bool.and(k9,True{}),rest)),e),
    +yes => paired(n,j,env,o,xs,d,c,ids,h0,h3,h5,all,inside,onward(c,Bool.and(Nat.is_lt(w,n1),seen(xs,j,ids,c)),yes,chain),s,go))

# Nothing runs below the last call.
def nothing(+env: G.Env, +xs: List<&2,List<&2,Nat>>) -> Agree(plan(0n,xs),env):
  {==}

def nested(q: Nat, +env: G.Env, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +i: Nat, +d: Nat, +v: S.Value,
           +h0: {G.lookup(env,B.v0()) == N.table(o,xs) : S.Value}, +h1: {v == S.word(i) : S.Value}, +h3: {G.lookup(env,B.v3()) == S.word(d) : S.Value},
           +all: {T.family(xs) == True{} : Bool}, +inside: {Nat.is_lt(d,129n) == True{} : Bool},
           go: @near: {Nat.is_lt(1n+d,129n) == True{} : Bool} -> @+chain: Chain(1n+S.rows(xs),xs,Nil{},S.cell(S.row_at(xs,i),4n)) ->
             @+kids: {T.named(S.row_at(xs,i),S.rows(xs)) == True{} : Bool} ->
             @+h4: {G.lookup(Q.opened(deeper(env,v)),B.v4()) == S.Good{S.Row{S.row_at(xs,i)}} : S.Value} ->
             @+h5: {G.lookup(Q.opened(deeper(env,v)),B.v5()) == S.word(S.cell(S.row_at(xs,i),4n)) : S.Value} ->
             Agree(S.passes(1n+S.rows(xs),plan(q,xs)),Q.opened(deeper(env,v)))) ->
  Agree(plan(1n+q,xs),deeper(env,v)):
  +low = lower(G.lookup(env,B.v3()),d,h3,inside)
  +row1 = S.row_at(xs,i)
  +a = S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(row1,4n)))
  +b = T.named(row1,S.rows(xs))
  +q = q
  called(q,deeper(env,v),o,xs,i,1n+d,h0,h1,low,
    +no => +yes => go(T.open(1n+d,inside,no),T.left(a,b,T.fetch(xs,i,xs,all,yes)),T.right(a,b,T.fetch(xs,i,xs,all,yes)),
      row(G.lookup(env,B.v0()),v,o,xs,i,h0,h1,yes),
      cell(S.apply(~S.index,S.member(G.lookup(env,B.v0()),4n),v),row1,row(G.lookup(env,B.v0()),v,o,xs,i,h0,h1,yes))))

def walk(n: Nat, k: Nat, +env: G.Env, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +d: Nat, +c: Nat, +r: List<&2,Nat>, +ids: List<&2,Nat>,
         +h0: {G.lookup(env,B.v0()) == N.table(o,xs) : S.Value}, +h3: {G.lookup(env,B.v3()) == S.word(d) : S.Value},
         +h4: {G.lookup(env,B.v4()) == S.Good{S.Row{r}} : S.Value}, +h5: {G.lookup(env,B.v5()) == S.word(c) : S.Value},
         +all: {T.family(xs) == True{} : Bool}, +chain: Chain(k,xs,ids,c),
         +kids: {T.named(r,S.rows(xs)) == True{} : Bool}, +inside: {Nat.is_lt(d,129n) == True{} : Bool}) ->
  Agree(S.passes(k,plan(n,xs)),env):
  match n k:
    case _ 0n: {==}
    case 0n 1n+ +j:
      +w = D.wide(c)
      visited(0n,j,env,o,xs,d,c,r,ids,h0,h3,h4,h5,all,chain,kids,inside,nothing(Q.child(env,S.Exact{},7n),xs),nothing(Q.child(env,S.Exact{},8n),xs),
        nothing(Q.child(env,S.Exact{},9n),xs),nothing(Q.side(env,S.Exact{}),xs),
        +in => +more => walk(0n,j,Q.moved(env),o,xs,d,S.cell(S.row_at(xs,w),6n),r,w <> ids,h0,h3,h4,
          further_link(G.lookup(env,B.v0()),G.lookup(env,B.v5()),o,xs,c,h0,h5,in),all,more,kids,inside))
    case 1n+ +q 1n+ +j:
      +w = D.wide(c)
      +v0 = G.lookup(env,B.v0())
      +v5 = G.lookup(env,B.v5())
      +v4 = G.lookup(env,B.v4())
      +low = lower(G.lookup(env,B.v3()),d,h3,inside)
      visited(1n+q,j,env,o,xs,d,c,r,ids,h0,h3,h4,h5,all,chain,kids,inside,
        nested(q,env,o,xs,D.wide(S.cell(r,7n)),d,S.widen32(S.member(v4,7n)),h0,child(v4,r,7n,h4),h3,all,inside,+near => +ch => +ks => +g4 => +g5 =>
          walk(q,1n+S.rows(xs),Q.opened(Q.child(env,S.Exact{},7n)),o,xs,1n+d,S.cell(S.row_at(xs,D.wide(S.cell(r,7n))),4n),S.row_at(xs,D.wide(S.cell(r,7n))),Nil{},h0,low,g4,g5,all,ch,ks,near)),
        nested(q,env,o,xs,D.wide(S.cell(r,8n)),d,S.widen32(S.member(v4,8n)),h0,child(v4,r,8n,h4),h3,all,inside,+near => +ch => +ks => +g4 => +g5 =>
          walk(q,1n+S.rows(xs),Q.opened(Q.child(env,S.Exact{},8n)),o,xs,1n+d,S.cell(S.row_at(xs,D.wide(S.cell(r,8n))),4n),S.row_at(xs,D.wide(S.cell(r,8n))),Nil{},h0,low,g4,g5,all,ch,ks,near)),
        nested(q,env,o,xs,D.wide(S.cell(r,9n)),d,S.widen32(S.member(v4,9n)),h0,child(v4,r,9n,h4),h3,all,inside,+near => +ch => +ks => +g4 => +g5 =>
          walk(q,1n+S.rows(xs),Q.opened(Q.child(env,S.Exact{},9n)),o,xs,1n+d,S.cell(S.row_at(xs,D.wide(S.cell(r,9n))),4n),S.row_at(xs,D.wide(S.cell(r,9n))),Nil{},h0,low,g4,g5,all,ch,ks,near)),
        nested(q,env,o,xs,w,d,S.widen32(v5),h0,link(v5,c,h5),h3,all,inside,+near => +ch => +ks => +g4 => +g5 =>
          walk(q,1n+S.rows(xs),Q.opened(Q.side(env,S.Exact{})),o,xs,1n+d,S.cell(S.row_at(xs,w),4n),S.row_at(xs,w),Nil{},h0,low,g4,g5,all,ch,ks,near)),
        +in => +more => walk(1n+q,j,Q.moved(env),o,xs,d,S.cell(S.row_at(xs,w),6n),r,w <> ids,h0,h3,h4,further_link(v0,v5,o,xs,c,h0,h5,in),all,more,kids,inside))

# A call from outside, at a depth above the cutoff.
def entry(n: Nat, +env: G.Env, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +i: Nat, +d: Nat,
          +h0: {G.lookup(env,B.v0()) == N.table(o,xs) : S.Value}, +h1: {G.lookup(env,B.v1()) == S.word(i) : S.Value}, +h3: {G.lookup(env,B.v3()) == S.word(d) : S.Value},
          +all: {T.family(xs) == True{} : Bool}, +inside: {Nat.is_lt(d,129n) == True{} : Bool}) ->
  Agree(plan(n,xs),env):
  match n:
    case 0n: {==}
    case 1n+ +q:
      +r = S.row_at(xs,i)
      +a = S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(r,4n)))
      +b = T.named(r,S.rows(xs))
      called(q,env,o,xs,i,d,h0,h1,h3,+no => +yes => walk(q,1n+S.rows(xs),Q.opened(env),o,xs,d,S.cell(r,4n),r,Nil{},h0,h3,
        row(G.lookup(env,B.v0()),G.lookup(env,B.v1()),o,xs,i,h0,h1,yes),
        cell(S.apply(~S.index,S.member(G.lookup(env,B.v0()),4n),G.lookup(env,B.v1())),r,row(G.lookup(env,B.v0()),G.lookup(env,B.v1()),o,xs,i,h0,h1,yes)),
        all,T.left(a,b,T.fetch(xs,i,xs,all,yes)),T.right(a,b,T.fetch(xs,i,xs,all,yes)),inside))

# The guarded tree of a call answers as the tree itself.
def answers(+n: Nat, +env: G.Env, +o: S.Atom, +xs: List<&2,List<&2,Nat>>, +i: Nat, +d: Nat,
            +h0: {G.lookup(env,B.v0()) == N.table(o,xs) : S.Value}, +h1: {G.lookup(env,B.v1()) == S.word(i) : S.Value}, +h3: {G.lookup(env,B.v3()) == S.word(d) : S.Value},
            root: T.Root(i,xs), +all: {T.family(xs) == True{} : Bool}, +inside: {Nat.is_lt(d,129n) == True{} : Bool}) ->
  {G.execute(checked(tree(n,1n+S.rows(xs))),env,S.Exact{}) == G.execute(Q.tree(n,1n+S.rows(xs)),env,S.Exact{}) : S.Value}:
  +p : S.Policy = S.Exact{}
  %Equal.sym(S.Value,G.execute(before(),env,p),S.bit(True{}),admitted(env,o,xs,i,d,h0,h1,h3,root,all,T.weaker(d,129n,inside))) :
    {S.choose(_,G.execute(tree(n,1n+S.rows(xs)),env,p),S.Fault{}) == G.execute(Q.tree(n,1n+S.rows(xs)),env,p) : S.Value}
  %schedule(n,1n+S.rows(xs)) : {G.execute(_,env,p) == G.execute(Q.tree(n,1n+S.rows(xs)),env,p) : S.Value}
  %Q.schedule(n,1n+S.rows(xs)) : {G.execute(code(plan(n,xs)),env,p) == G.execute(_,env,p) : S.Value}
  entry(n,env,o,xs,i,d,h0,h1,h3,all,inside)
