import Base
import ./Contracts.bend as K
import ./FrameCalls.bend as N
import ./FrameCode.bend as F
import ./FrameRule.bend as R
import ./FrameVisit.bend as V
import ./Goose.bend as G
import ./GuardEntry.bend as E
import ./GuardFrame.bend as A
import ./GuardInvoke.bend as I
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as M
import ./NestedModel.bend as W
import ./RegionCache.bend as Cache
import ./RegionCacheSource.bend as T
import ./RegionGraph.bend as H
import ./RegionImageCalls.bend as J
import ./RegionImageSource.bend as L
import ./RegionModel.bend as D
import ./RegionSource.bend as Q
import ./RegionCalls.bend as RB
import ./Requires.bend as P
import ./RunFrame.bend as Y
import ./RunRule.bend as Z
import ./Semantics.bend as S
import ./TailCalls.bend as TC
import ./RegionVisit.bend as WV
import ./Signed.bend as Signed
import ./SizeBounds.bend as B
import ./SizeCheckRoot.bend as Checked
import ./SizeRoot.bend as O
import ./TailGraph.bend as TG
import ./TailMemo.bend as TM
import ./TailNested.bend as Tail
import ./TailParts.bend as TP
import ./TailQueries.bend as TQ
import ./TailRun.bend as TR
import ./TailRule.bend as U
import ./BINDINGS.bend as BND
import ./GuardRule.bend as GR
import ./ImageCheck.bend as Image
import ./ImageTypeFrame.bend as Entry
import ./LayoutSchedule.bend as LS
import ./RegionRule.bend as RR
import ./RegionVisitSource.bend as RV
import ./SizeClass.bend as SC
import ./QueryAgreement.bend as Size
import ./SizeCheckQuery.bend as SizeChecked
import ./SizeGraph.bend as Layout

def rule(k: Nat) -> G.Expr:
  Y.precondition(P.rules(),k)

def repoliced(+tree: G.Expr,+e: G.Env,+f: G.Env,+q: S.Policy,+p: S.Policy,+v: S.Value,+w: S.Value,one: {f == e : G.Env},two: {p == q : S.Policy},
              three: {w == v : S.Value},run: {G.execute(tree,f,p) == w : S.Value}) -> {G.execute(tree,e,q) == v : S.Value}:
  %one : {G.execute(tree,_,q) == v : S.Value}
  %two : {G.execute(tree,f,_) == v : S.Value}
  %three : {G.execute(tree,f,p) == _ : S.Value}
  run

def blocked(+p: S.Policy,+tree: G.Expr,+e: G.Env,+v: S.Value,run: {G.execute(tree,e,p) == v : S.Value}) ->
  {G.execute(G.Block{G.Expanded{tree}},e,p) == v : S.Value}:
  run

# The table sizes that a source call was resolved with.
def at(+c: U.Mode,+n: Nat,+l: Nat,+xs: U.Rows(),+ys: U.Rows(),fit: V.Fit(F.Source{c,n,l},xs,ys)) -> {[n,l] == [S.rows(ys),S.rows(xs)] : List<&2,Nat>}:
  fit

def asked(check: Bool,+test: G.Expr,+tree: G.Expr) -> G.Expr:
  Bool.pick(G.Expr,check,G.If{test,G.Block{G.Expanded{tree}},G.Abort{}},G.Block{G.Expanded{tree}})

def region_code(+c: U.Mode,+n: Nat,+l: Nat) ->
  {F.callee(c,n,l,BND.call(15n),BND.frame_width()) == asked(U.strict(c),rule(BND.call(15n)),Q.tree(U.strict(c),1n+n,1n+l,1n+n)) : G.Expr}:
  match c:
    case U.Checked{}: {==}
    case U.Plain{_}: {==}

def image_plain(+p: S.Policy,+n: Nat,+l: Nat) -> {F.callee(U.Plain{p},n,l,BND.call(1n),BND.frame_image()) == L.classify(1n+n,1n+l) : G.Expr}:
  {==}

def image_checked(+n: Nat,+l: Nat) -> {F.callee(U.Checked{},n,l,BND.call(1n),BND.frame_image()) == J.checked(1n+n,1n+l) : G.Expr}:
  {==}
def root_plain(+p: S.Policy,+n: Nat,+l: Nat,+env: G.Env,+r: S.Value,+i: Nat) ->
  {N.frame(U.Plain{p},n,l,BND.call(5n),BND.frame_root(),BND.at(23n),BND.at(24n),env,r,S.word(i)) == S.seq(r,O.invoke(BND.root(),p,r,i)) : S.Value}:
  {==}

def root_checked(+n: Nat,+l: Nat,+env: G.Env,+r: S.Value,+i: Nat) ->
  {N.frame(U.Checked{},n,l,BND.call(5n),BND.frame_root(),BND.at(23n),BND.at(24n),env,r,S.word(i)) == S.seq(r,O.invoke(Checked.helper(),S.Exact{},r,i)) : S.Value}:
  {==}

def prepare_plain(+p: S.Policy,+n: Nat,+l: Nat,+env: G.Env,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {N.frame(U.Plain{p},n,l,BND.call(7n),BND.frame_prepare(),BND.at(31n),BND.at(32n),env,V.receiver(xs,ys),S.word(i)) == T.prepare(p,V.receiver(xs,ys),i) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def prepare_checked(+n: Nat,+l: Nat,+env: G.Env,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {N.frame(U.Checked{},n,l,BND.call(7n),BND.frame_prepare(),BND.at(31n),BND.at(32n),env,V.receiver(xs,ys),S.word(i)) ==
   S.choose(S.binary(S.And{},S.Exact{},S.bit(Nat.is_lt(i,S.rows(ys))),S.bit(B.small(i))),T.prepare(S.Exact{},V.receiver(xs,ys),i),S.Fault{}) : S.Value}:
  {==}

def prepare_model(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {N.prepare(F.Model{},G.EmptyEnv{},V.receiver(xs,ys),S.word(i)) == T.prepare(S.Exact{},V.receiver(xs,ys),i) : S.Value}:
  {==}

# The capture marks the nested size query as already expanded.
def sized(+c: Bool,+t: G.Expr) -> G.Expr:
  Bool.pick(G.Expr,c,G.If{G.RankedLayout{BND.size_owner(),5n,4n,BND.size_id(),Layout.shape()},G.Block{t},G.Abort{}},G.Block{t})

def queried(c: Bool,d: Nat,n: Nat) -> G.Expr:
  match c:
    case True{}: SizeChecked.tree(d,n)
    case False{}: Size.tree(d,n)

def scan(+c: Bool,+t: G.Expr,+l: Nat) -> G.Expr:
  A.frame(c,sized(c,G.Expanded{t}),A.fields(1n+l))

def guard(test: G.Expr,code: G.Expr) -> G.Expr:
  G.If{test,code,G.Abort{}}

def running(+c: Bool,+t: G.Expr,+l: Nat) -> G.Expr:
  +code = scan(c,t,l)
  Bool.pick(G.Expr,c,guard(rule(BND.call(9n)),Y.frame(guard(rule(BND.run_child()),code))),Y.frame(code))

def run_code(+c: U.Mode,+n: Nat,+l: Nat) ->
  {F.callee(c,n,l,BND.call(9n),BND.frame_run()) == running(U.strict(c),queried(U.strict(c),1n+n,1n+l),l) : G.Expr}:
  match c:
    case U.Checked{}: {==}
    case U.Plain{_}: {==}

def expanded(+p: S.Policy,+c: Bool,+t: G.Expr,+l: Nat,+env: G.Env) ->
  {G.execute(scan(c,t,l),env,p) == G.execute(A.frame(c,sized(c,t),A.fields(1n+l)),env,p) : S.Value}:
  match p c:
    case S.Exact{} True{}: {==}
    case S.Modulo{_} True{}: {==}
    case S.Exact{} False{}: {==}
    case S.Modulo{_} False{}: {==}

def program(+c: Bool,+xs: U.Rows(),+ys: U.Rows()) ->
  {A.frame(c,sized(c,queried(c,1n+S.rows(ys),1n+S.rows(xs))),A.fields(1n+S.rows(xs))) == A.program(c,xs,ys) : G.Expr}:
  match c:
    case True{}: {==}
    case False{}: {==}

# A failed check gives no value, and the checked rule fails with it.
def opened(+ok: Bool,+body: S.Value,+xs: U.Rows(),+r: X.Reply,go: @yes: {ok == True{} : Bool} -> {body == X.value(xs,r) : S.Value}) ->
  {S.choose(S.bit(ok),body,S.Fault{}) == X.value(xs,Bool.pick(X.Reply,ok,r,X.Failed{})) : S.Value}:
  match ok:
    case True{}: go({==})
    case False{}: {==}

def admitted(+test: S.Value,+ok: Bool,+body: S.Value,+xs: U.Rows(),+r: X.Reply,
             known: {test == S.bit(ok) : S.Value},go: @yes: {ok == True{} : Bool} -> {body == X.value(xs,r) : S.Value}) ->
  {S.choose(test,body,S.Fault{}) == X.value(xs,Bool.pick(X.Reply,ok,r,X.Failed{})) : S.Value}:
  %Equal.sym(S.Value,test,S.bit(ok),known) : {S.choose(_,body,S.Fault{}) == X.value(xs,Bool.pick(X.Reply,ok,r,X.Failed{})) : S.Value}
  opened(ok,body,xs,r,go)

def settled(+a: Bool,+b: Bool,+v: S.Value,known: {v == S.bit(Bool.or(a,b)) : S.Value},out: {a == False{} : Bool}) -> {v == S.bit(b) : S.Value}:
  %out : {v == S.bit(Bool.or(_,b)) : S.Value}
  known

# The checked image call, with its code and its answer opaque while they are
# joined: comparing them in place would run both nested queries.
def entered(+p: S.Policy,+from: G.Expr,+to: G.Expr,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,+goal: S.Value,
            same: {from == to : G.Expr},ran: {G.execute(to,Entry.input(xs,ys,i,env),p) == goal : S.Value}) ->
  {S.seq(V.receiver(xs,ys),S.seq(S.word(i),
     G.execute(from,G.Bind{BND.at(4n),S.word(i),G.Bind{BND.at(3n),V.receiver(xs,ys),env}},p))) == goal : S.Value}:
  %Equal.sym(G.Expr,from,to,same) :
    {S.seq(V.receiver(xs,ys),S.seq(S.word(i),
       G.execute(_,G.Bind{BND.at(4n),S.word(i),G.Bind{BND.at(3n),V.receiver(xs,ys),env}},p))) == goal : S.Value}
  ran

def image_body(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) -> S.Value:
  G.execute(J.program(SizeChecked.tree(1n+S.rows(ys),1n+S.rows(xs)),Image.code(1n+S.rows(ys),1n+S.rows(xs))),
    Entry.input(xs,ys,i,env),S.Exact{})

def image_guarded(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,+out: {X.outside(i,ys) == False{} : Bool}) ->
  {S.choose(J.gate(xs,ys,i),image_body(xs,ys,i,env),S.Fault{}) ==
   X.value(xs,Bool.pick(X.Reply,H.call(xs,ys,i),X.run(S.Exact{},xs,ys,i),X.Failed{})) : S.Value}:
  admitted(J.gate(xs,ys,i),H.call(xs,ys,i),image_body(xs,ys,i,env),xs,X.run(S.Exact{},xs,ys,i),
    settled(X.outside(i,ys),H.call(xs,ys,i),J.gate(xs,ys,i),J.guard(xs,ys,i),out),
    yes => J.run(xs,ys,i,env,J.allowed(xs,ys,i,out,yes)))

def image_ran(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,+out: {X.outside(i,ys) == False{} : Bool}) ->
  {G.execute(J.checked(1n+S.rows(ys),1n+S.rows(xs)),Entry.input(xs,ys,i,env),S.Exact{}) ==
   X.value(xs,Bool.pick(X.Reply,H.call(xs,ys,i),X.run(S.Exact{},xs,ys,i),X.Failed{})) : S.Value}:
  Equal.trans(S.Value,G.execute(J.checked(1n+S.rows(ys),1n+S.rows(xs)),Entry.input(xs,ys,i,env),S.Exact{}),
    S.choose(J.gate(xs,ys,i),image_body(xs,ys,i,env),S.Fault{}),
    X.value(xs,Bool.pick(X.Reply,H.call(xs,ys,i),X.run(S.Exact{},xs,ys,i),X.Failed{})),
    J.resolved(1n+S.rows(ys),1n+S.rows(xs),xs,ys,i,env),image_guarded(xs,ys,i,env,out))

def image_named(+c: U.Mode,+n: Nat,+l: Nat,+env: G.Env,+r: S.Value,+i: S.Value) ->
  {N.image(F.Source{c,n,l},env,r,i) ==
   S.seq(r,S.seq(i,G.execute(F.callee(c,n,l,BND.call(1n),BND.frame_image()),G.Bind{BND.at(4n),i,G.Bind{BND.at(3n),r,env}},U.policy(c)))) : S.Value}:
  {==}

def image_answer(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {Bool.pick(X.Reply,H.call(xs,ys,i),X.run(S.Exact{},xs,ys,i),X.Failed{}) == R.imaged(U.Checked{},xs,ys,i) : X.Reply}:
  {==}

def image_checks(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,+out: {X.outside(i,ys) == False{} : Bool}) ->
  {S.seq(V.receiver(xs,ys),S.seq(S.word(i),G.execute(F.callee(U.Checked{},S.rows(ys),S.rows(xs),BND.call(1n),BND.frame_image()),
     G.Bind{BND.at(4n),S.word(i),G.Bind{BND.at(3n),V.receiver(xs,ys),env}},S.Exact{}))) ==
   X.value(xs,Bool.pick(X.Reply,H.call(xs,ys,i),X.run(S.Exact{},xs,ys,i),X.Failed{})) : S.Value}:
  entered(S.Exact{},F.callee(U.Checked{},S.rows(ys),S.rows(xs),BND.call(1n),BND.frame_image()),J.checked(1n+S.rows(ys),1n+S.rows(xs)),xs,ys,i,env,
    X.value(xs,Bool.pick(X.Reply,H.call(xs,ys,i),X.run(S.Exact{},xs,ys,i),X.Failed{})),
    image_checked(S.rows(ys),S.rows(xs)),image_ran(xs,ys,i,env,out))

# The three spellings of a plain run are matched one at a time, with every
# row and environment as a variable.
def image_run(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {S.seq(V.receiver(xs,ys),S.seq(S.word(i),G.execute(F.callee(U.Plain{p},S.rows(ys),S.rows(xs),BND.call(1n),BND.frame_image()),
     G.Bind{BND.at(4n),S.word(i),G.Bind{BND.at(3n),V.receiver(xs,ys),env}},p))) == X.value(xs,X.run(p,xs,ys,i)) : S.Value}:
  entered(p,F.callee(U.Plain{p},S.rows(ys),S.rows(xs),BND.call(1n),BND.frame_image()),L.classify(1n+S.rows(ys),1n+S.rows(xs)),xs,ys,i,env,
    X.value(xs,X.run(p,xs,ys,i)),image_plain(p,S.rows(ys),S.rows(xs)),L.source(p,xs,ys,i,env))

def image_same(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> {X.run(p,xs,ys,i) == R.imaged(U.Plain{p},xs,ys,i) : X.Reply}:
  {==}

def image_free(+c: U.Mode,+q: S.Policy,+same: {U.policy(c) == q : S.Policy},+n: Nat,+l: Nat,+env: G.Env,+r: S.Value,+i: S.Value) ->
  {N.image(F.Source{c,n,l},env,r,i) ==
   S.seq(r,S.seq(i,G.execute(F.callee(c,n,l,BND.call(1n),BND.frame_image()),G.Bind{BND.at(4n),i,G.Bind{BND.at(3n),r,env}},q))) : S.Value}:
  %same : {N.image(F.Source{c,n,l},env,r,i) == S.seq(r,S.seq(i,G.execute(F.callee(c,n,l,BND.call(1n),BND.frame_image()),G.Bind{BND.at(4n),i,G.Bind{BND.at(3n),r,env}},_))) : S.Value}
  image_named(c,n,l,env,r,i)

def image_plainly(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {N.image(F.Source{U.Plain{p},S.rows(ys),S.rows(xs)},env,V.receiver(xs,ys),S.word(i)) == X.value(xs,R.imaged(U.Plain{p},xs,ys,i)) : S.Value}:
  %image_same(p,xs,ys,i) : {N.image(F.Source{U.Plain{p},S.rows(ys),S.rows(xs)},env,V.receiver(xs,ys),S.word(i)) == X.value(xs,_) : S.Value}
  Equal.trans(S.Value,N.image(F.Source{U.Plain{p},S.rows(ys),S.rows(xs)},env,V.receiver(xs,ys),S.word(i)),
    S.seq(V.receiver(xs,ys),S.seq(S.word(i),G.execute(F.callee(U.Plain{p},S.rows(ys),S.rows(xs),BND.call(1n),BND.frame_image()),
      G.Bind{BND.at(4n),S.word(i),G.Bind{BND.at(3n),V.receiver(xs,ys),env}},p))),
    X.value(xs,X.run(p,xs,ys,i)),image_free(U.Plain{p},p,{==},S.rows(ys),S.rows(xs),env,V.receiver(xs,ys),S.word(i)),image_run(p,xs,ys,i,env))

def image_strictly(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,+out: {X.outside(i,ys) == False{} : Bool}) ->
  {N.image(F.Source{U.Checked{},S.rows(ys),S.rows(xs)},env,V.receiver(xs,ys),S.word(i)) == X.value(xs,R.imaged(U.Checked{},xs,ys,i)) : S.Value}:
  %image_answer(xs,ys,i) : {N.image(F.Source{U.Checked{},S.rows(ys),S.rows(xs)},env,V.receiver(xs,ys),S.word(i)) == X.value(xs,_) : S.Value}
  Equal.trans(S.Value,N.image(F.Source{U.Checked{},S.rows(ys),S.rows(xs)},env,V.receiver(xs,ys),S.word(i)),
    S.seq(V.receiver(xs,ys),S.seq(S.word(i),G.execute(F.callee(U.Checked{},S.rows(ys),S.rows(xs),BND.call(1n),BND.frame_image()),
      G.Bind{BND.at(4n),S.word(i),G.Bind{BND.at(3n),V.receiver(xs,ys),env}},S.Exact{}))),
    X.value(xs,Bool.pick(X.Reply,H.call(xs,ys,i),X.run(S.Exact{},xs,ys,i),X.Failed{})),
    image_free(U.Checked{},S.Exact{},{==},S.rows(ys),S.rows(xs),env,V.receiver(xs,ys),S.word(i)),image_checks(xs,ys,i,env,out))

def image_source(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,+out: {X.outside(i,ys) == False{} : Bool}) ->
  {N.image(F.Source{c,S.rows(ys),S.rows(xs)},env,V.receiver(xs,ys),S.word(i)) == X.value(xs,R.imaged(c,xs,ys,i)) : S.Value}:
  match c:
    case U.Plain{+p}: image_plainly(p,xs,ys,i,env)
    case U.Checked{}: image_strictly(xs,ys,i,env,out)

def holding(+v: S.Value,+body: S.Value,+xs: U.Rows(),+r: X.Reply,
            go: @yes: {v == S.bit(True{}) : S.Value} -> {body == X.value(xs,r) : S.Value}) ->
  {S.choose(v,body,S.Fault{}) == X.value(xs,U.permit(v,r)) : S.Value}:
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

def scanned(+p: S.Policy,+c: Bool,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+env: G.Env,+v: S.Value,
            done: {G.execute(A.program(c,xs,ys),A.input(xs,ys,j,env),p) == v : S.Value}) ->
  {G.execute(scan(c,queried(c,1n+S.rows(ys),1n+S.rows(xs)),S.rows(xs)),A.input(xs,ys,j,env),p) == v : S.Value}:
  +t = queried(c,1n+S.rows(ys),1n+S.rows(xs))
  +e = A.input(xs,ys,j,env)
  %Equal.sym(S.Value,G.execute(scan(c,t,S.rows(xs)),e,p),G.execute(A.frame(c,sized(c,t),A.fields(1n+S.rows(xs))),e,p),
    expanded(p,c,t,S.rows(xs),e)) : {_ == v : S.Value}
  %Equal.sym(G.Expr,A.frame(c,sized(c,t),A.fields(1n+S.rows(xs))),A.program(c,xs,ys),program(c,xs,ys)) :
    {G.execute(_,e,p) == v : S.Value}
  done

def inserted(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+outer: G.Env) ->
  {G.execute(rule(BND.call(9n)),Y.input(xs,ys,i,outer),S.Exact{}) == Y.require(xs,ys,i) : S.Value}:
  +live = Nat.is_lt(i,S.rows(ys))
  +row = S.row_at(ys,i)
  +env = Y.input(xs,ys,i,outer)
  %Y.loaded(live,row,BND.run_id(),env,rule(BND.call(9n)),E.require(xs,ys,S.cell(row,1n)),{==}) :
    {G.execute(rule(BND.call(9n)),env,S.Exact{}) == E.either(S.bit(Cmp.is_lt(Signed.compare(i,0n))),_) : S.Value}
  {==}

def enter(+test: G.Expr,+code: G.Expr,+env: G.Env,+v: S.Value,
          allowed: {G.execute(test,env,S.Exact{}) == S.bit(True{}) : S.Value},
          done: {G.execute(code,env,S.Exact{}) == v : S.Value}) ->
  {G.execute(guard(test,code),env,S.Exact{}) == v : S.Value}:
  %Equal.sym(S.Value,G.execute(test,env,S.Exact{}),S.bit(True{}),allowed) :
    {S.choose(_,G.execute(code,env,S.Exact{}),S.Fault{}) == v : S.Value}
  done

def self_plain(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {G.execute(running(False{},queried(False{},1n+S.rows(ys),1n+S.rows(xs)),S.rows(xs)),Y.input(xs,ys,i,env),p) ==
   X.value(xs,U.self(U.Plain{p},xs,ys,i)) : S.Value}:
  Y.execute(p,xs,ys,i,env,scan(False{},queried(False{},1n+S.rows(ys),1n+S.rows(xs)),S.rows(xs)),sign => live => kind => mode =>
    +j = S.cell(S.row_at(ys,i),1n)
    scanned(p,False{},xs,ys,j,Y.input(xs,ys,i,env),GR.result(p,xs,ys,j),I.source(p,xs,ys,j,Y.input(xs,ys,i,env))))

def self_checked(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {G.execute(running(True{},queried(True{},1n+S.rows(ys),1n+S.rows(xs)),S.rows(xs)),Y.input(xs,ys,i,env),S.Exact{}) ==
   X.value(xs,U.self(U.Checked{},xs,ys,i)) : S.Value}:
  +code = scan(True{},queried(True{},1n+S.rows(ys),1n+S.rows(xs)),S.rows(xs))
  +inner = guard(rule(BND.run_child()),code)
  +e = Y.input(xs,ys,i,env)
  +v = Y.require(xs,ys,i)
  %Equal.sym(S.Value,G.execute(rule(BND.call(9n)),e,S.Exact{}),v,inserted(xs,ys,i,env)) :
    {S.choose(_,G.execute(Y.frame(inner),e,S.Exact{}),S.Fault{}) == X.value(xs,U.self(U.Checked{},xs,ys,i)) : S.Value}
  holding(v,G.execute(Y.frame(inner),e,S.Exact{}),xs,Z.run(S.Exact{},xs,ys,i),+ok =>
    Y.execute(S.Exact{},xs,ys,i,env,inner,sign => live => kind => mode =>
      +j = S.cell(S.row_at(ys,i),1n)
      +allowed = Y.child(xs,ys,i,ok,sign,live,kind,mode)
      enter(rule(BND.run_child()),code,A.input(xs,ys,j,e),GR.result(S.Exact{},xs,ys,j),allowed,
        scanned(S.Exact{},True{},xs,ys,j,e,GR.result(S.Exact{},xs,ys,j),I.checked(xs,ys,j,e,allowed)))))

# The checks and the policy of one mode, each replaced by its other name
# while the mode is still a variable.
def self_named(+a: Bool,+b: Bool,+checks: {a == b : Bool},+p: S.Policy,+q: S.Policy,+mode: {p == q : S.Policy},
               +xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,+v: S.Value,
               known: {G.execute(running(a,queried(a,1n+S.rows(ys),1n+S.rows(xs)),S.rows(xs)),Y.input(xs,ys,i,env),p) == v : S.Value}) ->
  {G.execute(running(b,queried(b,1n+S.rows(ys),1n+S.rows(xs)),S.rows(xs)),Y.input(xs,ys,i,env),q) == v : S.Value}:
  %checks : {G.execute(running(_,queried(_,1n+S.rows(ys),1n+S.rows(xs)),S.rows(xs)),Y.input(xs,ys,i,env),q) == v : S.Value}
  %mode : {G.execute(running(a,queried(a,1n+S.rows(ys),1n+S.rows(xs)),S.rows(xs)),Y.input(xs,ys,i,env),_) == v : S.Value}
  known

def selves(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {G.execute(running(U.strict(c),queried(U.strict(c),1n+S.rows(ys),1n+S.rows(xs)),S.rows(xs)),Y.input(xs,ys,i,env),U.policy(c)) == X.value(xs,U.self(c,xs,ys,i)) : S.Value}:
  match c:
    case U.Checked{}:
      self_named(True{},U.strict(U.Checked{}),{==},S.Exact{},U.policy(U.Checked{}),{==},xs,ys,i,env,X.value(xs,U.self(U.Checked{},xs,ys,i)),self_checked(xs,ys,i,env))
    case U.Plain{+p}:
      self_named(False{},U.strict(U.Plain{p}),{==},p,U.policy(U.Plain{p}),{==},xs,ys,i,env,X.value(xs,U.self(U.Plain{p},xs,ys,i)),self_plain(p,xs,ys,i,env))

def self_source(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {N.run(F.Source{c,S.rows(ys),S.rows(xs)},env,V.receiver(xs,ys),S.word(i)) == X.value(xs,U.self(c,xs,ys,i)) : S.Value}:
  %Equal.sym(G.Expr,F.callee(c,S.rows(ys),S.rows(xs),BND.call(9n),BND.frame_run()),running(U.strict(c),queried(U.strict(c),1n+S.rows(ys),1n+S.rows(xs)),S.rows(xs)),
    run_code(c,S.rows(ys),S.rows(xs))) :
    {S.seq(V.receiver(xs,ys),S.seq(S.word(i),G.execute(_,G.Bind{BND.at(43n),S.word(i),G.Bind{BND.at(42n),V.receiver(xs,ys),env}},U.policy(c)))) ==
     X.value(xs,U.self(c,xs,ys,i)) : S.Value}
  selves(c,xs,ys,i,env)

# A width query behind its entry condition.
def measured(+ok: Bool,+body: S.Value,+xs: U.Rows(),+r: Cache.Reply,
             go: @yes: {ok == True{} : Bool} -> {body == Cache.value(xs,r) : S.Value}) ->
  {S.choose(S.bit(ok),body,S.Fault{}) == Cache.value(xs,Bool.pick(Cache.Reply,ok,r,Cache.Failed{})) : S.Value}:
  match ok:
    case True{}: go({==})
    case False{}: {==}

def legal(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,ok: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  H.Safe(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),1n,xs,ys,SC.At{i}):
  +a = H.valid(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),1n,xs,ys,SC.At{i})
  +b = S.region_budget(Layout.shape(),13n,4n,H.memo(),xs,ys,i)
  LS.head(a,b,LS.both(a,b,ok))

# The width code stays a variable where its value is compared.
def answered(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Cache.Reply:
  RR.run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),p,1n,xs,ys,SC.At{i},0n)

def replaced(+p: S.Policy,-a: G.Expr,-b: G.Expr,-e: G.Env,-w: S.Value,-x: Cache.Reply,-y: Cache.Reply,+xs: U.Rows(),code: {a == b : G.Expr},reply: {x == y : Cache.Reply},
             run: {G.execute(a,e,p) == w : S.Value},ok: {w == Cache.value(xs,x) : S.Value}) ->
  {G.execute(b,e,p) == Cache.value(xs,y) : S.Value}:
  %code : {G.execute(_,e,p) == Cache.value(xs,y) : S.Value}
  %reply : {G.execute(a,e,p) == Cache.value(xs,_) : S.Value}
  Equal.trans(S.Value,G.execute(a,e,p),w,Cache.value(xs,x),run,ok)

def region_plain(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {G.execute(Q.tree(False{},1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys)),RV.input(V.receiver(xs,ys),S.word(i),env),p) ==
   Cache.value(xs,answered(p,xs,ys,i)) : S.Value}:
  repoliced(Q.tree(False{},1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys)),RV.input(V.receiver(xs,ys),S.word(i),env),
    RV.input(WV.receiver(xs,ys),S.word(i),env),p,RB.policy(False{},p),Cache.value(xs,answered(p,xs,ys,i)),
    RR.result(RB.policy(False{},p),xs,ys,i),{==},{==},{==},
    Q.execute(False{},p,xs,ys,i,env,{==}))

def region_checked(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,on: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.execute(Q.tree(True{},1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys)),RV.input(V.receiver(xs,ys),S.word(i),env),S.Exact{}) ==
   Cache.value(xs,answered(S.Exact{},xs,ys,i)) : S.Value}:
  repoliced(Q.tree(True{},1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys)),RV.input(V.receiver(xs,ys),S.word(i),env),
    RV.input(WV.receiver(xs,ys),S.word(i),env),S.Exact{},RB.policy(True{},S.Exact{}),Cache.value(xs,answered(S.Exact{},xs,ys,i)),
    RR.result(RB.policy(True{},S.Exact{}),xs,ys,i),{==},{==},{==},
    Q.execute(True{},S.Exact{},xs,ys,i,env,legal(xs,ys,i,on)))

def region_guarded(+tree: G.Expr,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {G.execute(G.If{rule(BND.call(15n)),G.Block{G.Expanded{tree}},G.Abort{}},RV.input(V.receiver(xs,ys),S.word(i),env),S.Exact{}) ==
   S.choose(S.bit(H.allowed(xs,ys,i)),G.execute(tree,RV.input(V.receiver(xs,ys),S.word(i),env),S.Exact{}),S.Fault{}) : S.Value}:
  {==}

def region_opened(+tree: G.Expr) -> {G.If{rule(BND.call(15n)),G.Block{G.Expanded{tree}},G.Abort{}} == asked(True{},rule(BND.call(15n)),tree) : G.Expr}:
  {==}

def region_closed(+tree: G.Expr) -> {G.Block{G.Expanded{tree}} == asked(False{},rule(BND.call(15n)),tree) : G.Expr}:
  {==}

def region_limited(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {Bool.pick(Cache.Reply,H.allowed(xs,ys,i),answered(S.Exact{},xs,ys,i),Cache.Failed{}) == R.width(U.Checked{},xs,ys,i) : Cache.Reply}:
  {==}

def region_unlimited(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> {answered(p,xs,ys,i) == R.width(U.Plain{p},xs,ys,i) : Cache.Reply}:
  {==}

def region_loose(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {G.execute(asked(False{},rule(BND.call(15n)),Q.tree(False{},1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys))),RV.input(V.receiver(xs,ys),S.word(i),env),p) ==
   Cache.value(xs,R.width(U.Plain{p},xs,ys,i)) : S.Value}:
  +tree = Q.tree(False{},1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys))
  +e = RV.input(V.receiver(xs,ys),S.word(i),env)
  +r = answered(p,xs,ys,i)
  replaced(p,G.Block{G.Expanded{tree}},asked(False{},rule(BND.call(15n)),tree),e,Cache.value(xs,r),r,R.width(U.Plain{p},xs,ys,i),xs,
    region_closed(tree),region_unlimited(p,xs,ys,i),blocked(p,tree,e,Cache.value(xs,r),region_plain(p,xs,ys,i,env)),{==})

def region_strict(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {G.execute(asked(True{},rule(BND.call(15n)),Q.tree(True{},1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys))),RV.input(V.receiver(xs,ys),S.word(i),env),S.Exact{}) ==
   Cache.value(xs,R.width(U.Checked{},xs,ys,i)) : S.Value}:
  +tree = Q.tree(True{},1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys))
  +e = RV.input(V.receiver(xs,ys),S.word(i),env)
  +r = answered(S.Exact{},xs,ys,i)
  +ok = H.allowed(xs,ys,i)
  +v = G.execute(tree,e,S.Exact{})
  replaced(S.Exact{},G.If{rule(BND.call(15n)),G.Block{G.Expanded{tree}},G.Abort{}},asked(True{},rule(BND.call(15n)),tree),e,S.choose(S.bit(ok),v,S.Fault{}),
    Bool.pick(Cache.Reply,ok,r,Cache.Failed{}),R.width(U.Checked{},xs,ys,i),xs,
    region_opened(tree),region_limited(xs,ys,i),region_guarded(tree,xs,ys,i,env),
    measured(ok,v,xs,r,yes => region_checked(xs,ys,i,env,yes)))

def region_named(+a: Bool,+b: Bool,+checks: {a == b : Bool},+p: S.Policy,+q: S.Policy,+mode: {p == q : S.Policy},
                 +l: Nat,+n: Nat,+e: G.Env,+v: S.Value,
                 known: {G.execute(asked(a,rule(BND.call(15n)),Q.tree(a,l,n,l)),e,p) == v : S.Value}) ->
  {G.execute(asked(b,rule(BND.call(15n)),Q.tree(b,l,n,l)),e,q) == v : S.Value}:
  %checks : {G.execute(asked(_,rule(BND.call(15n)),Q.tree(_,l,n,l)),e,q) == v : S.Value}
  %mode : {G.execute(asked(a,rule(BND.call(15n)),Q.tree(a,l,n,l)),e,_) == v : S.Value}
  known

def region_ready(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {G.execute(asked(U.strict(c),rule(BND.call(15n)),Q.tree(U.strict(c),1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys))),RV.input(V.receiver(xs,ys),S.word(i),env),U.policy(c)) ==
   Cache.value(xs,R.width(c,xs,ys,i)) : S.Value}:
  match c:
    case U.Plain{+p}:
      region_named(False{},U.strict(U.Plain{p}),{==},p,U.policy(U.Plain{p}),{==},1n+S.rows(ys),1n+S.rows(xs),RV.input(V.receiver(xs,ys),S.word(i),env),
        Cache.value(xs,R.width(U.Plain{p},xs,ys,i)),region_loose(p,xs,ys,i,env))
    case U.Checked{}:
      region_named(True{},U.strict(U.Checked{}),{==},S.Exact{},U.policy(U.Checked{}),{==},1n+S.rows(ys),1n+S.rows(xs),RV.input(V.receiver(xs,ys),S.word(i),env),
        Cache.value(xs,R.width(U.Checked{},xs,ys,i)),region_strict(xs,ys,i,env))

def region_source(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {N.region(F.Source{c,S.rows(ys),S.rows(xs)},env,V.receiver(xs,ys),S.word(i)) == Cache.value(xs,R.width(c,xs,ys,i)) : S.Value}:
  %Equal.sym(G.Expr,F.callee(c,S.rows(ys),S.rows(xs),BND.call(15n),BND.frame_width()),asked(U.strict(c),rule(BND.call(15n)),Q.tree(U.strict(c),1n+S.rows(ys),1n+S.rows(xs),1n+S.rows(ys))),
    region_code(c,S.rows(ys),S.rows(xs))) :
    {S.seq(V.receiver(xs,ys),S.seq(S.word(i),G.execute(_,G.Bind{BND.at(103n),S.word(i),G.Bind{BND.at(102n),V.receiver(xs,ys),env}},U.policy(c)))) ==
     Cache.value(xs,R.width(c,xs,ys,i)) : S.Value}
  region_ready(c,xs,ys,i,env)

def rooted(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,sign: {Cmp.is_lt(Signed.compare(i,0n)) == False{} : Bool},
           live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {O.invoke(BND.root(),p,V.receiver(xs,ys),i) == O.result(xs,S.row_at(ys,i),True{}) : S.Value}:
  +row = S.row_at(ys,i)
  %Equal.sym(S.Value,O.invoke(BND.root(),p,V.receiver(xs,ys),i),
    S.choose(S.bit(Cmp.is_lt(Signed.compare(i,0n))),S.bit(False{}),O.check(xs,ys,i,Nat.is_lt(i,S.rows(ys)))),O.expand(p,xs,ys,i)) :
    {_ == O.result(xs,row,True{}) : S.Value}
  %Equal.sym(Bool,Cmp.is_lt(Signed.compare(i,0n)),False{},sign) :
    {S.choose(S.bit(_),S.bit(False{}),O.check(xs,ys,i,Nat.is_lt(i,S.rows(ys)))) == O.result(xs,row,True{}) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},live) : {O.check(xs,ys,i,_) == O.result(xs,row,True{}) : S.Value}
  O.lookup(xs,ys,i,True{})

def allowed(+live: Bool,+ok: Bool,+v: S.Value,yes: {live == True{} : Bool}) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(live),S.bit(ok)),v,S.Fault{}) == S.within(ok,v) : S.Value}:
  match live ok:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: LS.absurd({S.choose(S.binary(S.And{},S.Exact{},S.bit(False{}),S.bit(ok)),v,S.Fault{}) == S.within(ok,v) : S.Value},LS.impossible(yes))

def same(+n: Nat) -> {n == Nat.sub(n,0n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+m: {==}

def model_tail(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) ->
  {BND.tail_model(S.rows(ys),24n,T.input(xs,ys),S.word(i)) == X.value(xs,U.run(1n+S.rows(ys),U.Plain{S.Exact{}},xs,ys,i)) : S.Value}:
  Tail.model(S.rows(ys),24n,{==},xs)(ys,i)

def tail_model(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {N.tail(F.Model{},env,V.receiver(xs,ys),S.word(i)) == X.value(xs,R.tailed(U.Plain{S.Exact{}},xs,ys,i)) : S.Value}:
  %same(S.rows(ys)) : {BND.tail_model(_,24n,T.input(xs,ys),S.word(i)) == X.value(xs,U.run(1n+S.rows(ys),U.Plain{S.Exact{}},xs,ys,i)) : S.Value}
  model_tail(xs,ys,i)

# The tail query, entered through its own condition.
def tail_tree(+c: Bool,+n: Nat,+l: Nat) -> G.Expr:
  G.descend(1n+n,1n+l,G.resolve(TP.enforced(c,BND.tail_region(BND.tail_loop())),1n+n,1n+l))

def tail_code(+c: U.Mode,+n: Nat,+l: Nat) ->
  {F.callee(c,n,l,BND.call(12n),BND.frame_tail()) == TQ.asked(U.strict(c),rule(BND.call(12n)),tail_tree(U.strict(c),n,l)) : G.Expr}:
  match c:
    case U.Checked{}: {==}
    case U.Plain{_}: {==}

def tail_rule(+p: S.Policy,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {G.execute(rule(BND.call(12n)),TM.start(xs,ys,i,env),p) == S.bit(TG.allowed(xs,ys,i)) : S.Value}:
  {==}

def tail_entered(+p: S.Policy,+from: G.Expr,+to: G.Expr,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,+goal: S.Value,
                 same: {from == to : G.Expr},ran: {G.execute(to,TM.start(xs,ys,i,env),p) == goal : S.Value}) ->
  {S.seq(V.receiver(xs,ys),S.seq(S.word(i),
     G.execute(from,G.Bind{BND.at(68n),S.word(i),G.Bind{BND.at(67n),V.receiver(xs,ys),env}},p))) == goal : S.Value}:
  %Equal.sym(G.Expr,from,to,same) :
    {S.seq(V.receiver(xs,ys),S.seq(S.word(i),
       G.execute(_,G.Bind{BND.at(68n),S.word(i),G.Bind{BND.at(67n),V.receiver(xs,ys),env}},p))) == goal : S.Value}
  ran

def tail_ran(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {G.execute(TQ.asked(U.strict(c),rule(BND.call(12n)),tail_tree(U.strict(c),S.rows(ys),S.rows(xs))),TM.start(xs,ys,i,env),U.policy(c)) ==
   X.value(xs,U.allow(c,TG.allowed(xs,ys,i),U.run(1n+S.rows(ys),c,xs,ys,i))) : S.Value}:
  TQ.called(c,rule(BND.call(12n)),tail_tree(U.strict(c),S.rows(ys),S.rows(xs)),TM.start(xs,ys,i,env),xs,U.run(1n+S.rows(ys),c,xs,ys,i),
    TG.allowed(xs,ys,i),tail_rule(U.policy(c),xs,ys,i,env),_ => TR.execute(c,xs,ys,i,env))

def tail_named(+c: U.Mode,+n: Nat,+l: Nat,+env: G.Env,+r: S.Value,+i: S.Value) ->
  {N.tail(F.Source{c,n,l},env,r,i) ==
   S.seq(r,S.seq(i,G.execute(F.callee(c,n,l,BND.call(12n),BND.frame_tail()),G.Bind{BND.at(68n),i,G.Bind{BND.at(67n),r,env}},U.policy(c)))) : S.Value}:
  {==}

def tail_source(+c: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env) ->
  {N.tail(F.Source{c,S.rows(ys),S.rows(xs)},env,V.receiver(xs,ys),S.word(i)) == X.value(xs,R.tailed(c,xs,ys,i)) : S.Value}:
  Equal.trans(S.Value,N.tail(F.Source{c,S.rows(ys),S.rows(xs)},env,V.receiver(xs,ys),S.word(i)),
    S.seq(V.receiver(xs,ys),S.seq(S.word(i),G.execute(F.callee(c,S.rows(ys),S.rows(xs),BND.call(12n),BND.frame_tail()),
      G.Bind{BND.at(68n),S.word(i),G.Bind{BND.at(67n),V.receiver(xs,ys),env}},U.policy(c)))),
    X.value(xs,R.tailed(c,xs,ys,i)),tail_named(c,S.rows(ys),S.rows(xs),env,V.receiver(xs,ys),S.word(i)),
    tail_entered(U.policy(c),F.callee(c,S.rows(ys),S.rows(xs),BND.call(12n),BND.frame_tail()),TQ.asked(U.strict(c),rule(BND.call(12n)),tail_tree(U.strict(c),S.rows(ys),S.rows(xs))),
      xs,ys,i,env,X.value(xs,R.tailed(c,xs,ys,i)),tail_code(c,S.rows(ys),S.rows(xs)),tail_ran(c,xs,ys,i,env)))

def first(l: List<&2,Nat>) -> Nat:
  match l:
    case a <> _: a
    case []: 0n

def second(l: List<&2,Nat>) -> Nat:
  match l:
    case _ <> b <> _: b
    case _: 0n

# The six facts, for the model and for both source programs.
def run(+m: F.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,fit: V.Fit(m,xs,ys)) ->
  {N.run(m,env,V.receiver(xs,ys),S.word(i)) == X.value(xs,U.self(F.way(m),xs,ys,i)) : S.Value}:
  match m:
    case F.Model{}: W.self(xs,ys,i)
    case F.Source{+c,+n,+l}:
      %Equal.sym(List<&2,Nat>,[n,l],[S.rows(ys),S.rows(xs)],fit) :
        {N.run(F.Source{c,first(_),second(_)},env,V.receiver(xs,ys),S.word(i)) == X.value(xs,U.self(c,xs,ys,i)) : S.Value}
      self_source(c,xs,ys,i,env)

def image(+m: F.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,fit: V.Fit(m,xs,ys),out: {X.outside(i,ys) == False{} : Bool}) ->
  {N.image(m,env,V.receiver(xs,ys),S.word(i)) == X.value(xs,R.imaged(F.way(m),xs,ys,i)) : S.Value}:
  match m:
    case F.Model{}: W.image(xs,ys,i)
    case F.Source{+c,+n,+l}:
      %Equal.sym(List<&2,Nat>,[n,l],[S.rows(ys),S.rows(xs)],fit) :
        {N.image(F.Source{c,first(_),second(_)},env,V.receiver(xs,ys),S.word(i)) == X.value(xs,R.imaged(c,xs,ys,i)) : S.Value}
      image_source(c,xs,ys,i,env,out)

def region(+m: F.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,fit: V.Fit(m,xs,ys)) ->
  {N.region(m,env,V.receiver(xs,ys),S.word(i)) == Cache.value(xs,R.width(F.way(m),xs,ys,i)) : S.Value}:
  match m:
    case F.Model{}: D.query(xs,ys,i)
    case F.Source{+c,+n,+l}:
      %Equal.sym(List<&2,Nat>,[n,l],[S.rows(ys),S.rows(xs)],fit) :
        {N.region(F.Source{c,first(_),second(_)},env,V.receiver(xs,ys),S.word(i)) == Cache.value(xs,R.width(c,xs,ys,i)) : S.Value}
      region_source(c,xs,ys,i,env)

def root(+m: F.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,+sign: {Cmp.is_lt(Signed.compare(i,0n)) == False{} : Bool},
         live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {N.root(m,env,V.receiver(xs,ys),S.word(i)) == O.result(xs,S.row_at(ys,i),True{}) : S.Value}:
  match m:
    case F.Model{}: rooted(S.Exact{},xs,ys,i,sign,live)
    case F.Source{U.Plain{+p},+n,+l}: rooted(p,xs,ys,i,sign,live)
    case F.Source{U.Checked{},+n,+l}:
      +plain = O.invoke(BND.root(),S.Exact{},V.receiver(xs,ys),i)
      Equal.trans(S.Value,N.root(F.Source{U.Checked{},n,l},env,V.receiver(xs,ys),S.word(i)),O.invoke(Checked.helper(),S.Exact{},V.receiver(xs,ys),i),
        O.result(xs,S.row_at(ys,i),True{}),root_checked(n,l,env,V.receiver(xs,ys),i),
        Equal.trans(S.Value,O.invoke(Checked.helper(),S.Exact{},V.receiver(xs,ys),i),plain,O.result(xs,S.row_at(ys,i),True{}),
          Checked.same(xs,ys,i,sign),rooted(S.Exact{},xs,ys,i,sign,live)))

def prepare(+m: F.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,live: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {N.prepare(m,env,V.receiver(xs,ys),S.word(i)) ==
   Bool.pick(S.Value,U.strict(F.way(m)),S.within(B.small(i),T.prepare(F.policy(m),V.receiver(xs,ys),i)),T.prepare(F.policy(m),V.receiver(xs,ys),i)) : S.Value}:
  match m:
    case F.Model{}: {==}
    case F.Source{U.Plain{+p},+n,+l}: prepare_plain(p,n,l,env,xs,ys,i)
    case F.Source{U.Checked{},+n,+l}:
      +v = T.prepare(S.Exact{},V.receiver(xs,ys),i)
      Equal.trans(S.Value,N.prepare(F.Source{U.Checked{},n,l},env,V.receiver(xs,ys),S.word(i)),
        S.choose(S.binary(S.And{},S.Exact{},S.bit(Nat.is_lt(i,S.rows(ys))),S.bit(B.small(i))),v,S.Fault{}),S.within(B.small(i),v),
        prepare_checked(n,l,env,xs,ys,i),allowed(Nat.is_lt(i,S.rows(ys)),B.small(i),v,live))

def tail(+m: F.Mode,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+env: G.Env,fit: V.Fit(m,xs,ys)) ->
  {N.tail(m,env,V.receiver(xs,ys),S.word(i)) == X.value(xs,R.tailed(F.way(m),xs,ys,i)) : S.Value}:
  match m:
    case F.Model{}: tail_model(xs,ys,i,env)
    case F.Source{+c,+n,+l}:
      %Equal.sym(List<&2,Nat>,[n,l],[S.rows(ys),S.rows(xs)],fit) :
        {N.tail(F.Source{c,first(_),second(_)},env,V.receiver(xs,ys),S.word(i)) == X.value(xs,R.tailed(c,xs,ys,i)) : S.Value}
      tail_source(c,xs,ys,i,env)
