import Base
import ./BINDINGS.bend as Site
import ./Bits.bend as B
import ./Bucket.bend as H
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./ListCapacity.bend as Capacity
import ./ListProbe.bend as Probe
import ./ListResult.bend as ResultTable
import ./ListWindow.bend as W
import ./LoopAgreement.bend as Agreement
import ./Model.bend as M
import ./RehashBounds.bend as Q
import ./Requires.bend as Requires
import ./Ring.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeSyncResult.bend as R

# The only rule inserted into the scan tests the mask passed to
# the pair hash. Slot 6 carries the very same mask between rounds.
def ask(mark: Bool) -> G.Expr:
  +guard : G.Expr = G.Binary{S.Le{},G.Name{11n},G.Boundary{False{},63n}}
  +last = Bool.pick(G.Expr,mark,G.If{guard,C.body1(),G.Abort{}},C.body1())
  G.Call{1n,G.Let{9n,G.Widen32{G.Member{8n,0n}},G.Let{10n,G.Widen32{G.Member{8n,1n}},G.Let{11n,G.Name{6n},last}}}}

def step(i: G.Expr) -> G.Expr:
  G.Compute{S.Plus{},False{},i,G.Integer{1n}}

def pass(+i: G.Expr, child: G.Expr) -> G.Expr:
  G.Let{0n,G.Name{0n},G.Let{2n,G.Name{2n},G.Let{5n,G.Name{5n},G.Let{6n,G.Name{6n},G.Let{7n,i,child}}}}}

def next(child: G.Expr) -> G.Expr:
  pass(step(G.Name{7n}),child)

def probing(child: G.Expr) -> G.Expr:
  pass(G.Name{7n},G.Let{8n,G.Name{8n},G.Let{13n,G.Name{13n},child}})

def seek() -> G.Expr:
  +value : G.Expr = G.Column{G.Member{0n,Site.slots()},G.Pair{G.Name{13n},G.Integer{Site.marker()}}}
  +test : G.Expr = G.Binary{S.SignedGe32{},value,G.Integer{0n}}
  +j : G.Expr = G.Binary{S.BitAnd{64n},step(G.Name{13n}),G.Name{6n}}
  G.If{test,G.Let{13n,G.Share{j},probing(G.Recur{})},G.Name{13n}}

def column(t: G.Expr, +k: Nat) -> G.Expr:
  G.Revise{t,G.Pair{G.Name{13n},G.Pair{G.Integer{k},G.Member{8n,k}}}}

def update() -> G.Expr:
  G.Update{0n,Site.slots(),column(column(column(G.Member{0n,Site.slots()},0n),1n),2n)}

def place(child: G.Expr) -> G.Expr:
  G.Let{0n,update(),next(child)}

def found(child: G.Expr) -> G.Expr:
  G.Let{13n,G.Name{14n},place(child)}

def query(fuel: Nat) -> G.Expr:
  G.Share{probing(G.Expanded{G.descend(fuel,0n,seek())})}

def locate(fuel: Nat, child: G.Expr) -> G.Expr:
  G.Let{14n,query(fuel),found(child)}

def insert(fuel: Nat, mark: Bool, child: G.Expr) -> G.Expr:
  G.Let{13n,G.Share{ask(mark)},locate(fuel,child)}

def vacant() -> G.Expr:
  G.Binary{S.SignedLt32{},G.Member{8n,Site.marker()},G.Integer{0n}}

def visit(fuel: Nat, mark: Bool, +child: G.Expr) -> G.Expr:
  G.If{vacant(),next(child),insert(fuel,mark,child)}

def read() -> G.Expr:
  G.Index{G.Name{5n},G.Name{7n}}

def scan(fuel: Nat, mark: Bool) -> G.Expr:
  G.If{G.Binary{S.Lt{},G.Name{7n},G.Length{G.Name{5n}}},
       G.Let{8n,read(),visit(fuel,mark,G.Recur{})},G.Name{0n}}

def run(k: Nat, fuel: Nat, mark: Bool) -> G.Expr:
  G.descend(k,0n,scan(fuel,mark))

def val(x: G.Expr, e: G.Env) -> S.Value:
  G.execute(x,e,S.Exact{})

def EqualAt(a: G.Expr, b: G.Expr, +e: G.Env) -> Data:
  {val(a,e) == val(b,e) : S.Value}

def check(m: S.Value) -> S.Value:
  S.binary(S.Le{},S.Exact{},m,S.boundary(False{},63n))

def Allowed(e: G.Env) -> Data:
  {check(G.lookup(e,6n)) == S.bit(True{}) : S.Value}

def asked(+e: G.Env, ok: Allowed(e)) -> EqualAt(ask(True{}),ask(False{}),e):
  +x = S.widen32(S.member(G.lookup(e,8n),0n))
  +y = S.widen32(S.member(G.lookup(e,8n),1n))
  +m = G.lookup(e,6n)
  +answer = val(C.body1(),G.Bind{11n,m,G.Bind{10n,y,G.Bind{9n,x,e}}})
  %Equal.sym(S.Value,check(m),S.bit(True{}),ok) :
    {S.seq(x,S.seq(y,S.seq(m,S.choose(_,answer,S.Fault{})))) == S.seq(x,S.seq(y,S.seq(m,answer))) : S.Value}
  {==}

def staged(flag: Bool, +v: S.Value, a: @+x:S.Value -> S.Value, b: @+x:S.Value -> S.Value,
           same: {a(v) == b(v) : S.Value}) -> {S.stage(flag,v,a) == S.stage(flag,v,b) : S.Value}:
  match flag v:
    case True{} S.Fault{}: {==}
    case True{} S.Good{x}: same
    case False{} S.Fault{}: {==}
    case False{} S.Good{x}: same

def bound(+i: Nat, +x: G.Expr, +e: G.Env) -> G.Env:
  G.Bind{i,val(x,e),e}

def hold(+i: Nat, +x: G.Expr, +a: G.Expr, +b: G.Expr, +e: G.Env, same: EqualAt(a,b,bound(i,x,e))) ->
  EqualAt(G.Let{i,x,a},G.Let{i,x,b},e):
  staged(G.replaces(i,x),val(x,e),+v => val(a,G.Bind{i,v,e}),+v => val(b,G.Bind{i,v,e}),same)

def Same(+k: Nat, +fuel: Nat) -> Type:
  @+e:G.Env -> @ok:Allowed(e) -> EqualAt(run(k,fuel,True{}),run(k,fuel,False{}),e)

# Passing the unchanged bindings through a continue and through a
# completed insertion preserves the guard on the next hash call.
def carried(+v: G.Env, i: S.Value) -> G.Env:
  G.Bind{7n,i,G.Bind{6n,G.lookup(v,6n),G.Bind{5n,G.lookup(v,5n),G.Bind{2n,G.lookup(v,2n),G.Bind{0n,G.lookup(v,0n),v}}}}}

def onward(+e: G.Env, i: S.Value, child: S.Value) -> S.Value:
  S.seq(G.lookup(e,0n),S.seq(G.lookup(e,2n),S.seq(G.lookup(e,5n),S.seq(G.lookup(e,6n),S.seq(i,child)))))

def move(+k: Nat, +fuel: Nat, +e: G.Env, ok: Allowed(e), rest: Same(k,fuel)) ->
  EqualAt(next(run(k,fuel,True{})),next(run(k,fuel,False{})),e):
  +i = val(step(G.Name{7n}),e)
  +tail = carried(e,i)
  +a = val(run(k,fuel,True{}),tail)
  +b = val(run(k,fuel,False{}),tail)
  %Equal.sym(S.Value,a,b,rest(tail,ok)) : {onward(e,i,_) == onward(e,i,b) : S.Value}
  {==}

def write(+k: Nat, +fuel: Nat, +e: G.Env, ok: Allowed(e), rest: Same(k,fuel)) ->
  EqualAt(place(run(k,fuel,True{})),place(run(k,fuel,False{})),e):
  hold(0n,update(),next(run(k,fuel,True{})),next(run(k,fuel,False{})),e,
    move(k,fuel,bound(0n,update(),e),ok,rest))

def sought(+k: Nat, +fuel: Nat, +e: G.Env, ok: Allowed(e), rest: Same(k,fuel)) ->
  EqualAt(found(run(k,fuel,True{})),found(run(k,fuel,False{})),e):
  hold(13n,G.Name{14n},place(run(k,fuel,True{})),place(run(k,fuel,False{})),e,
    write(k,fuel,bound(13n,G.Name{14n},e),ok,rest))

def located(+k: Nat, +fuel: Nat, +e: G.Env, ok: Allowed(e), rest: Same(k,fuel)) ->
  EqualAt(locate(fuel,run(k,fuel,True{})),locate(fuel,run(k,fuel,False{})),e):
  hold(14n,query(fuel),found(run(k,fuel,True{})),found(run(k,fuel,False{})),e,
    sought(k,fuel,bound(14n,query(fuel),e),ok,rest))

def installed(+k: Nat, +fuel: Nat, +e: G.Env, +ok: Allowed(e), rest: Same(k,fuel)) ->
  EqualAt(insert(fuel,True{},run(k,fuel,True{})),insert(fuel,False{},run(k,fuel,False{})),e):
  +a = locate(fuel,run(k,fuel,True{}))
  +b = locate(fuel,run(k,fuel,False{}))
  +j = val(ask(False{}),e)
  %Equal.sym(S.Value,val(ask(True{}),e),j,asked(e,ok)) :
    {S.chain(_,+v => val(a,G.Bind{13n,v,e})) == S.chain(j,+v => val(b,G.Bind{13n,v,e})) : S.Value}
  hold(13n,G.Share{ask(False{})},a,b,e,located(k,fuel,G.Bind{13n,j,e},ok,rest))

def visited(+k: Nat, +fuel: Nat, +e: G.Env, +ok: Allowed(e), skip: Same(k,fuel), place_row: Same(k,fuel)) ->
  EqualAt(visit(fuel,True{},run(k,fuel,True{})),visit(fuel,False{},run(k,fuel,False{})),e):
  +a = val(next(run(k,fuel,True{})),e)
  +b = val(next(run(k,fuel,False{})),e)
  +x = val(insert(fuel,True{},run(k,fuel,True{})),e)
  +y = val(insert(fuel,False{},run(k,fuel,False{})),e)
  +test = val(vacant(),e)
  %Equal.sym(S.Value,a,b,move(k,fuel,e,ok,skip)) : {S.choose(test,_,x) == S.choose(test,b,y) : S.Value}
  %Equal.sym(S.Value,x,y,installed(k,fuel,e,ok,place_row)) : {S.choose(test,b,_) == S.choose(test,b,y) : S.Value}
  {==}

def equal(k: Nat, +fuel: Nat, +e: G.Env, +ok: Allowed(e)) ->
  EqualAt(run(k,fuel,True{}),run(k,fuel,False{}),e):
  match k:
    case 0n: {==}
    case 1n+ +j:
      +a = visit(fuel,True{},run(j,fuel,True{}))
      +b = visit(fuel,False{},run(j,fuel,False{}))
      +x = val(G.Let{8n,read(),a},e)
      +y = val(G.Let{8n,read(),b},e)
      +gate = val(G.Binary{S.Lt{},G.Name{7n},G.Length{G.Name{5n}}},e)
      %Equal.sym(S.Value,x,y,hold(8n,read(),a,b,e,visited(j,fuel,bound(8n,read(),e),ok,
        +tail => valid => equal(j,fuel,tail,valid),+tail => valid => equal(j,fuel,tail,valid)))) :
        {S.choose(gate,_,G.lookup(e,0n)) == S.choose(gate,y,G.lookup(e,0n)) : S.Value}
      {==}

# A scan starts at zero and receives the checked mask. Neither the
# probing loop nor the write of the selected slot can rebind slot 6.
def filled(+k: Nat, mark: Bool) -> G.Expr:
  pass(G.Integer{0n},G.Expanded{run(k,k,mark)})

def project() -> G.Expr:
  G.Let{0n,G.Name{15n},G.Member{0n,Site.slots()}}

def commit() -> G.Expr:
  G.Let{0n,G.Update{0n,Site.slots(),G.Name{16n}},G.Name{0n}}

def results(k: Nat, mark: Bool) -> G.Expr:
  G.Let{16n,G.Let{15n,filled(k,mark),project()},commit()}

def copied(+k: Nat, +e: G.Env, ok: Allowed(e)) -> EqualAt(filled(k,True{}),filled(k,False{}),e):
  +i = S.word(0n)
  +env = carried(e,i)
  +a = val(run(k,k,True{}),env)
  +b = val(run(k,k,False{}),env)
  %Equal.sym(S.Value,a,b,equal(k,k,env,ok)) : {onward(e,i,_) == onward(e,i,b) : S.Value}
  {==}

def output(incoming: S.Value, +e: G.Env) -> S.Value:
  S.bind(S.bind(incoming,+v => val(project(),G.Bind{15n,v,e})),+t => val(commit(),G.Bind{16n,t,e}))

def saved(+k: Nat, +e: G.Env, ok: Allowed(e)) -> EqualAt(results(k,True{}),results(k,False{}),e):
  +b = val(filled(k,False{}),e)
  %Equal.sym(S.Value,val(filled(k,True{}),e),b,copied(k,e,ok)) : {output(_,e) == output(b,e) : S.Value}
  {==}

def mask() -> G.Expr:
  G.Share{G.Compute{S.Minus{},False{},G.Name{2n},G.Integer{1n}}}

def masked(k: Nat, mark: Bool) -> G.Expr:
  G.Let{6n,mask(),results(k,mark)}

def resize() -> G.Expr:
  +cell : G.Expr = G.MaskWord{32n}
  +row : G.Expr = G.RowCell{cell,G.RowCell{cell,G.RowCell{cell,G.EmptyRow{}}}}
  G.Share{G.Update{0n,Site.slots(),G.Fit{G.Member{0n,Site.slots()},G.Pair{G.Name{2n},row}}}}

def clear() -> G.Expr:
  G.Update{0n,Site.slots(),G.Clear{G.Member{0n,Site.slots()}}}

def resized(k: Nat, mark: Bool) -> G.Expr:
  G.Let{0n,resize(),masked(k,mark)}

def emptied(k: Nat, mark: Bool) -> G.Expr:
  G.Let{0n,clear(),resized(k,mark)}

def ready(k: Nat, mark: Bool) -> G.Expr:
  G.Let{5n,G.Member{0n,Site.slots()},emptied(k,mark)}

def Ready(c: Nat) -> Data:
  {check(S.calculate(S.Minus{},False{},S.Exact{},S.word(c),S.word(1n))) == S.bit(True{}) : S.Value}

def ready_mask(+c: Nat, +m: Nat, eq: {c == 1n+m : Nat}, small: Q.Small(c), ok: H.Allowed(63n,m)) -> Ready(c):
  %Equal.sym(S.Value,S.calculate(S.Minus{},False{},S.Exact{},S.word(c),S.word(1n)),S.word(m),
    ResultTable.previous(c,m,S.Exact{},eq,small)) : {check(_) == S.bit(True{}) : S.Value}
  ok

def enough(+k: Nat, +small: Q.Small(Z.weight(k))) -> Ready(Z.weight(k)):
  +cap = Capacity.exponent(k,small)
  ready_mask(Z.weight(k),Z.mask(k),{==},small,
    Probe.allowed(k,F.gap(k,63n,W.bound(k,64n,R.later(k,63n,cap)))))

def cleared(+k: Nat, +c: Nat, +e: G.Env, ok: Ready(c)) ->
  EqualAt(ready(k,True{}),ready(k,False{}),G.Bind{2n,S.word(c),e}):
  +env : G.Env = G.Bind{2n,S.word(c),e}
  +old : G.Expr = G.Member{0n,Site.slots()}
  +a = bound(5n,old,env)
  +b = bound(0n,clear(),a)
  +d = bound(0n,resize(),b)
  hold(5n,old,emptied(k,True{}),emptied(k,False{}),env,
    hold(0n,clear(),resized(k,True{}),resized(k,False{}),a,
      hold(0n,resize(),masked(k,True{}),masked(k,False{}),b,
        hold(6n,mask(),results(k,True{}),results(k,False{}),d,saved(k,bound(6n,mask(),d),ok)))))

# Identify the sizing loop of the captured tree with the model used
# by the capacity proof, before introducing the two different scans.
def count() -> G.Expr:
  +c : G.Expr = G.Compute{S.Plus{},False{},G.Member{0n,Site.count()},G.Integer{1n}}
  +t : G.Expr = G.Binary{S.SignedMul{False{}},G.Integer{2n},c}
  +test : G.Expr = G.Binary{S.SignedLe{},G.Name{2n},t}
  +twice : G.Expr = G.Binary{S.ShiftLeft{64n},G.Name{2n},G.Integer{1n}}
  G.If{test,G.Let{2n,twice,G.Let{0n,G.Name{0n},G.Let{2n,G.Name{2n},G.Recur{}}}},G.Name{2n}}

def width(k: Nat) -> G.Expr:
  G.Let{3n,G.Let{0n,G.Name{0n},G.Let{2n,G.Name{2n},G.Expanded{G.descend(k,0n,count())}}},G.Let{2n,G.Name{3n},G.Name{2n}}}

def entry(+k: Nat, mark: Bool) -> G.Expr:
  G.Block{G.Let{1n,G.Name{0n},G.Let{2n,G.Share{G.Integer{Site.base()}},G.Let{4n,width(k),G.Let{2n,G.Name{4n},ready(k,mark)}}}}}

def plain(+xs: W.Rows(), +hs: Nat) ->
  {G.prepare(C.tree(),C.inputs(xs,hs)) == entry(1n+S.rows(xs),False{}) : G.Expr}:
  Agreement.same_expanded(xs,hs)

def enforced(+xs: W.Rows(), +hs: Nat) ->
  {G.prepare(K.enforce(C.tree(),Requires.rules()),C.inputs(xs,hs)) == entry(1n+S.rows(xs),True{}) : G.Expr}:
  Agreement.guarded_expanded(xs,hs)

def size_env(r: S.Atom, x: Nat, e: G.Env) -> G.Env:
  G.Bind{2n,S.word(x),G.Bind{0n,S.Good{r},e}}

def measure(k: Nat, +r: S.Atom, x: Nat) -> S.Value:
  M.loop0_0(k,S.Good{r},S.Good{r},S.word(x))

def ordered(k: Nat, +r: S.Atom, +x: Nat, +tail: G.Env) ->
  {measure(k,r,x) == G.execute(G.descend(k,0n,count()),size_env(r,x,tail),S.Exact{}) : S.Value}:
  match k:
    case 0n: {==}
    case 1n+ +j:
      +y = B.low(64n,B.shift(1n,x))
      +e : G.Env = G.Bind{2n,S.word(y),size_env(r,x,tail)}
      +test = S.binary(S.SignedLe{},S.Exact{},S.word(x),
        Capacity.twice(S.calculate(S.Plus{},False{},S.Exact{},S.member(S.Good{r},Site.count()),S.word(1n))))
      %ordered(j,r,y,e) : {S.choose(test,measure(j,r,y),S.word(x)) == S.choose(test,_,S.word(x)) : S.Value}
      {==}

def initial(+r: S.Atom) -> G.Env:
  G.Bind{2n,S.word(Site.base()),G.Bind{1n,S.Good{r},G.Bind{0n,S.Good{r},G.EmptyEnv{}}}}

def input(r: S.Atom) -> G.Env:
  G.Bind{0n,S.Good{r},G.EmptyEnv{}}

def after_width(k: Nat, mark: Bool, r: S.Atom, size: S.Value) -> S.Value:
  S.bind(S.bind(size,+d => S.bind(d,+c => c)),+w =>
    S.bind(w,+v => G.execute(ready(k,mark),G.Bind{2n,v,G.Bind{4n,w,initial(r)}},S.Exact{})))

def planned(+k: Nat, +mark: Bool, +r: S.Atom) ->
  {G.execute(entry(k,mark),input(r),S.Exact{}) == after_width(k,mark,r,measure(k,r,Site.base())) : S.Value}:
  %ordered(k,r,Site.base(),initial(r)) :
    {after_width(k,mark,r,_) == after_width(k,mark,r,measure(k,r,Site.base())) : S.Value}
  {==}

def safe(+k: Nat, +r: S.Atom, +c: Nat, size: {measure(k,r,Site.base()) == S.word(c) : S.Value}, ok: Ready(c)) ->
  {G.execute(entry(k,True{}),input(r),S.Exact{}) == G.execute(entry(k,False{}),input(r),S.Exact{}) : S.Value}:
  +width = measure(k,r,Site.base())
  %Equal.sym(S.Value,G.execute(entry(k,True{}),input(r),S.Exact{}),after_width(k,True{},r,width),planned(k,True{},r)) :
    {_ == G.execute(entry(k,False{}),input(r),S.Exact{}) : S.Value}
  %Equal.sym(S.Value,G.execute(entry(k,False{}),input(r),S.Exact{}),after_width(k,False{},r,width),planned(k,False{},r)) :
    {after_width(k,True{},r,width) == _ : S.Value}
  %Equal.sym(S.Value,width,S.word(c),size) :
    {after_width(k,True{},r,_) == after_width(k,False{},r,_) : S.Value}
  cleared(k,c,G.Bind{4n,S.word(c),initial(r)},ok)

def atom(xs: W.Rows(), hs: Nat) -> S.Atom:
  S.Field{Site.slots(),S.Table{xs},S.Field{Site.count(),S.Word{hs},S.EmptyRecord{}}}

def transfer(+a: G.Expr, +b: G.Expr, +env: G.Env, +left: G.Expr, +right: G.Expr, +start: G.Env,
             first: {G.prepare(a,env) == left : G.Expr}, second: {G.prepare(b,env) == right : G.Expr},
             inputs: {env == start : G.Env}, equal: {G.execute(left,start,S.Exact{}) == G.execute(right,start,S.Exact{}) : S.Value}) ->
  {G.eval(a,env,S.Exact{}) == G.eval(b,env,S.Exact{}) : S.Value}:
  %Equal.sym(G.Expr,G.prepare(a,env),left,first) :
    {G.execute(_,env,S.Exact{}) == G.eval(b,env,S.Exact{}) : S.Value}
  %Equal.sym(G.Expr,G.prepare(b,env),right,second) :
    {G.execute(left,env,S.Exact{}) == G.execute(_,env,S.Exact{}) : S.Value}
  %Equal.sym(G.Env,env,start,inputs) :
    {G.execute(left,_,S.Exact{}) == G.execute(right,_,S.Exact{}) : S.Value}
  equal

def calls(+xs: W.Rows(), +c: Nat, +v: S.Value,
          evidence: ResultTable.Rebuilt(xs,c,Capacity.loop(1n+S.rows(xs),Probe.record(xs,c),Site.base()),v)) ->
  {G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(xs,c),S.Exact{}) == G.eval(C.tree(),C.inputs(xs,c),S.Exact{}) : S.Value}:
  (+k,size,small,floor,large,short,done) = evidence
  +n : Nat = 1n+S.rows(xs)
  +r = atom(xs,c)
  transfer(K.enforce(C.tree(),Requires.rules()),C.tree(),C.inputs(xs,c),entry(n,True{}),entry(n,False{}),input(r),
    enforced(xs,c),plain(xs,c),{==},safe(n,r,Z.weight(k),size,enough(k,small)))
