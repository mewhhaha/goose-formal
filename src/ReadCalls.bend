import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Requires
import ./Semantics.bend as S
import ./Signed.bend as Z

# The enforced and ordinary source share the argument bindings.
# Only the enforced body tests count after the last strict let.
def access(k: Nat) -> G.Expr:
  G.Widen32{G.Column{G.Member{0n,17n},G.Pair{G.Name{7n},G.Integer{k}}}}

def ask(mark: Bool) -> G.Expr:
  +guard : G.Expr = G.Binary{S.SignedGt{},G.Name{11n},G.Integer{0n}}
  +last = Bool.pick(G.Expr,mark,G.If{guard,C.body1(),G.Abort{}},C.body1())
  G.Call{1n,G.Let{8n,access(0n),G.Let{9n,access(2n),G.Let{10n,access(1n),G.Let{11n,G.Name{2n},last}}}}}

def row() -> G.Expr:
  G.Let{7n,G.Name{5n},G.Second{G.Pair{G.Index{G.Member{0n,17n},G.Name{7n}},G.Name{7n}}}}

def put_read() -> G.Expr:
  G.Update{0n,17n,G.Revise{G.Member{0n,17n},G.Pair{G.Name{5n},G.Pair{G.Integer{3n},
    G.Column{G.Member{0n,37n},G.Pair{G.Name{13n},G.Integer{0n}}}}}}}

def put_bucket() -> G.Expr:
  G.Update{0n,37n,G.Revise{G.Member{0n,37n},G.Pair{G.Name{13n},G.Pair{G.Integer{0n},G.Cast32{G.Name{5n}}}}}}

def increment() -> G.Expr:
  G.Compute{S.Plus{},False{},G.Name{5n},G.Integer{1n}}

def next(child: G.Expr) -> G.Expr:
  G.Let{0n,G.Name{0n},G.Let{2n,G.Name{2n},G.Let{5n,increment(),G.Let{6n,G.Name{6n},child}}}}

def pushed(child: G.Expr) -> G.Expr:
  G.Let{0n,put_bucket(),next(child)}

def joined(child: G.Expr) -> G.Expr:
  G.Let{0n,put_read(),pushed(child)}

def request(mark: Bool, child: G.Expr) -> G.Expr:
  G.Let{13n,ask(mark),joined(child)}

def insert(mark: Bool, child: G.Expr) -> G.Expr:
  G.Let{7n,row(),request(mark,child)}

def test() -> G.Expr:
  G.Binary{S.SignedLt{},G.Name{5n},G.Name{6n}}

def scan(mark: Bool) -> G.Expr:
  G.If{test(),insert(mark,G.Recur{}),G.Name{0n}}

def run(k: Nat, mark: Bool) -> G.Expr:
  G.descend(k,0n,scan(mark))

def carries(c: Nat, v: S.Value, i: S.Value, n: S.Value, tail: G.Env) -> G.Env:
  G.Bind{6n,n,G.Bind{5n,i,G.Bind{2n,S.word(c),G.Bind{0n,v,tail}}}}

def Ready(c: Nat) -> Data:
  {S.bit(Cmp.is_gt(Z.compare(c,0n))) == S.bit(True{}) : S.Value}

def read(v: S.Value, i: S.Value, k: Nat) -> S.Value:
  S.widen32(S.apply(~S.column,S.member(v,17n),S.apply(~S.pair,i,S.word(k))))

def asked(+c: Nat, +v: S.Value, +i: S.Value, +n: S.Value, +tail: G.Env, +at: S.Value, ok: Ready(c)) ->
  {G.execute(ask(True{}),G.Bind{7n,at,carries(c,v,i,n,tail)},S.Exact{}) ==
   G.execute(ask(False{}),G.Bind{7n,at,carries(c,v,i,n,tail)},S.Exact{}) : S.Value}:
  +x = read(v,at,0n)
  +y = read(v,at,2n)
  +z = read(v,at,1n)
  +env : G.Env = G.Bind{7n,at,carries(c,v,i,n,tail)}
  +frame : G.Env = G.Bind{11n,S.word(c),G.Bind{10n,z,G.Bind{9n,y,G.Bind{8n,x,env}}}}
  +answer = G.execute(C.body1(),frame,S.Exact{})
  %Equal.sym(S.Value,S.bit(Cmp.is_gt(Z.compare(c,0n))),S.bit(True{}),ok) :
    {S.seq(x,S.seq(y,S.seq(z,S.choose(_,answer,S.Fault{})))) == S.seq(x,S.seq(y,S.seq(z,answer))) : S.Value}
  {==}

def sequence(v: S.Value, a: S.Value, b: S.Value, ok: {a == b : S.Value}) ->
  {S.seq(v,a) == S.seq(v,b) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{x}: ok

def changed(v: S.Value, f: @+v:S.Value -> S.Value, g: @+v:S.Value -> S.Value, ok: @+x:S.Value -> {f(x) == g(x) : S.Value}) ->
  {S.chain(v,f) == S.chain(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{x}: ok(S.Good{x})

def Same(+k: Nat, +c: Nat, +v: S.Value, +i: S.Value, +n: S.Value, +tail: G.Env) -> Data:
  {G.execute(run(k,True{}),carries(c,v,i,n,tail),S.Exact{}) ==
   G.execute(run(k,False{}),carries(c,v,i,n,tail),S.Exact{}) : S.Value}

def inc(i: S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},i,S.word(1n))

def Based(+k: Nat, +c: Nat, +n: S.Value) -> Type:
  @+v:S.Value -> @+i:S.Value -> @+tail:G.Env -> Same(k,c,v,i,n,tail)

def three(+v: S.Value, +a: S.Value, +b: S.Value, +x: S.Value, +y: S.Value, held: {x == y : S.Value}) ->
  {S.seq(v,S.seq(a,S.seq(b,x))) == S.seq(v,S.seq(a,S.seq(b,y))) : S.Value}:
  %Equal.sym(S.Value,x,y,held) : {S.seq(v,S.seq(a,S.seq(b,_))) == S.seq(v,S.seq(a,S.seq(b,y))) : S.Value}
  {==}

def with_row(c: Nat, v: S.Value, i: S.Value, n: S.Value, tail: G.Env, at: S.Value, j: S.Value) -> G.Env:
  G.Bind{13n,j,G.Bind{7n,at,carries(c,v,i,n,tail)}}

def proceed(+k: Nat, +c: Nat, +v: S.Value, +i: S.Value, +n: S.Value, +tail: G.Env, +at: S.Value, +j: S.Value,
            +a: S.Value, +b: S.Value, rest: Based(k,c,n)) ->
  {G.execute(next(run(k,True{})),G.Bind{0n,b,G.Bind{0n,a,with_row(c,v,i,n,tail,at,j)}},S.Exact{}) ==
   G.execute(next(run(k,False{})),G.Bind{0n,b,G.Bind{0n,a,with_row(c,v,i,n,tail,at,j)}},S.Exact{}) : S.Value}:
  +saved : G.Env = G.Bind{0n,b,G.Bind{0n,a,with_row(c,v,i,n,tail,at,j)}}
  +env = carries(c,b,inc(i),n,saved)
  three(b,inc(i),n,G.execute(run(k,True{}),env,S.Exact{}),
    G.execute(run(k,False{}),env,S.Exact{}),rest(b,inc(i),saved))

def finish(+k: Nat, +c: Nat, +v: S.Value, +i: S.Value, +n: S.Value, +tail: G.Env, +at: S.Value, +j: S.Value,
           +a: S.Value, rest: Based(k,c,n)) ->
  {G.execute(pushed(run(k,True{})),G.Bind{0n,a,with_row(c,v,i,n,tail,at,j)},S.Exact{}) ==
   G.execute(pushed(run(k,False{})),G.Bind{0n,a,with_row(c,v,i,n,tail,at,j)},S.Exact{}) : S.Value}:
  +e : G.Env = G.Bind{0n,a,with_row(c,v,i,n,tail,at,j)}
  changed(G.execute(put_bucket(),e,S.Exact{}),
    +b => G.execute(next(run(k,True{})),G.Bind{0n,b,e},S.Exact{}),
    +b => G.execute(next(run(k,False{})),G.Bind{0n,b,e},S.Exact{}),
    +b => proceed(k,c,v,i,n,tail,at,j,a,b,rest))

def write(+k: Nat, +c: Nat, +v: S.Value, +i: S.Value, +n: S.Value, +tail: G.Env, +at: S.Value, +j: S.Value, rest: Based(k,c,n)) ->
  {G.execute(joined(run(k,True{})),with_row(c,v,i,n,tail,at,j),S.Exact{}) ==
   G.execute(joined(run(k,False{})),with_row(c,v,i,n,tail,at,j),S.Exact{}) : S.Value}:
  +e = with_row(c,v,i,n,tail,at,j)
  changed(G.execute(put_read(),e,S.Exact{}),
    +a => G.execute(pushed(run(k,True{})),G.Bind{0n,a,e},S.Exact{}),
    +a => G.execute(pushed(run(k,False{})),G.Bind{0n,a,e},S.Exact{}),
    +a => finish(k,c,v,i,n,tail,at,j,a,rest))

def route(+k: Nat, +c: Nat, +v: S.Value, +i: S.Value, +n: S.Value, +tail: G.Env, +at: S.Value, ok: Ready(c), rest: Based(k,c,n)) ->
  {G.execute(request(True{},run(k,True{})),G.Bind{7n,at,carries(c,v,i,n,tail)},S.Exact{}) ==
   G.execute(request(False{},run(k,False{})),G.Bind{7n,at,carries(c,v,i,n,tail)},S.Exact{}) : S.Value}:
  +e : G.Env = G.Bind{7n,at,carries(c,v,i,n,tail)}
  +slot = G.execute(ask(False{}),e,S.Exact{})
  +plain = G.execute(request(False{},run(k,False{})),e,S.Exact{})
  %Equal.sym(S.Value,G.execute(ask(True{}),e,S.Exact{}),slot,asked(c,v,i,n,tail,at,ok)) :
    {S.bind(_,+j => G.execute(joined(run(k,True{})),G.Bind{13n,j,e},S.Exact{})) == plain : S.Value}
  +caller : G.Env = G.Bind{13n,slot,e}
  sequence(slot,G.execute(joined(run(k,True{})),caller,S.Exact{}),
    G.execute(joined(run(k,False{})),caller,S.Exact{}),write(k,c,v,i,n,tail,at,slot,rest))

def go(+k: Nat, +c: Nat, +v: S.Value, +i: S.Value, +n: S.Value, +tail: G.Env, ok: Ready(c), rest: Based(k,c,n)) ->
  {G.execute(insert(True{},run(k,True{})),carries(c,v,i,n,tail),S.Exact{}) ==
   G.execute(insert(False{},run(k,False{})),carries(c,v,i,n,tail),S.Exact{}) : S.Value}:
  +e = carries(c,v,i,n,tail)
  +at = G.execute(row(),e,S.Exact{})
  +here : G.Env = G.Bind{7n,at,e}
  sequence(at,G.execute(request(True{},run(k,True{})),here,S.Exact{}),
    G.execute(request(False{},run(k,False{})),here,S.Exact{}),route(k,c,v,i,n,tail,at,ok,rest))

def step(+k: Nat, +c: Nat, +v: S.Value, +i: S.Value, +n: S.Value, +tail: G.Env, ok: Ready(c), rest: Based(k,c,n)) ->
  Same(1n+k,c,v,i,n,tail):
  +e = carries(c,v,i,n,tail)
  +left = G.execute(insert(True{},run(k,True{})),e,S.Exact{})
  +right = G.execute(insert(False{},run(k,False{})),e,S.Exact{})
  +bit = G.execute(test(),e,S.Exact{})
  %Equal.sym(S.Value,left,right,go(k,c,v,i,n,tail,ok,rest)) :
    {S.choose(bit,_,v) == S.choose(bit,right,v) : S.Value}
  {==}

def equal(k: Nat, +c: Nat, +v: S.Value, +i: S.Value, +n: S.Value, +tail: G.Env, +ok: Ready(c)) -> Same(k,c,v,i,n,tail):
  match k:
    case 0n: {==}
    case 1n+ +j:
      step(j,c,v,i,n,tail,ok,+w => +u => +e => equal(j,c,w,u,n,e,ok))

def Rows() -> Data: List<&2,List<&2,Nat>>

def project() -> G.Expr:
  G.Let{0n,G.Name{14n},G.Pair{G.Member{0n,17n},G.Member{0n,37n}}}

def commit() -> G.Expr:
  G.Let{0n,G.Update{0n,17n,G.First{G.Name{15n}}},G.Let{0n,G.Update{0n,37n,G.Second{G.Name{15n}}},G.Name{0n}}}

def filled(k: Nat, mark: Bool) -> G.Expr:
  G.Let{0n,G.Name{0n},G.Let{2n,G.Name{2n},G.Let{5n,G.Integer{0n},
    G.Let{6n,G.Length{G.Member{0n,17n}},G.Expanded{run(k,mark)}}}}}

def results(k: Nat, mark: Bool) -> G.Expr:
  G.Let{15n,G.Let{14n,filled(k,mark),project()},commit()}

def resize() -> G.Expr:
  G.Share{G.Update{0n,37n,G.Fit{G.Member{0n,37n},G.Pair{G.Name{2n},G.RowCell{G.MaskWord{32n},G.EmptyRow{}}}}}}

def clear() -> G.Expr:
  G.Update{0n,37n,G.Clear{G.Member{0n,37n}}}

def sized(k: Nat, mark: Bool) -> G.Expr:
  G.Let{0n,resize(),results(k,mark)}

def ready(k: Nat, mark: Bool) -> G.Expr:
  G.Let{0n,clear(),sized(k,mark)}

def count() -> G.Expr:
  +test : G.Expr = G.Binary{S.SignedLe{},G.Compute{S.Plus{},False{},G.Name{2n},G.Name{2n}},G.Length{G.Member{0n,17n}}}
  +twice : G.Expr = G.Binary{S.ShiftLeft{64n},G.Name{2n},G.Integer{1n}}
  G.If{test,G.Let{2n,twice,G.Let{0n,G.Name{0n},G.Let{2n,G.Name{2n},G.Recur{}}}},G.Name{2n}}

def width(k: Nat) -> G.Expr:
  G.Let{3n,G.Let{0n,G.Name{0n},G.Let{2n,G.Name{2n},G.Expanded{G.descend(k,0n,count())}}},G.Let{2n,G.Name{3n},G.Name{2n}}}

def entry(+k: Nat, mark: Bool) -> G.Expr:
  G.Block{G.Let{1n,G.Name{0n},G.Let{2n,G.Share{G.Integer{1024n}},G.Let{4n,width(k),G.Let{2n,G.Name{4n},ready(k,mark)}}}}}

def plain(+xs: Rows(), +hs: Rows()) ->
  {G.prepare(C.tree(),C.inputs(xs,hs)) == entry(1n+S.rows(xs),False{}) : G.Expr}:
  {==}

def enforced(+xs: Rows(), +hs: Rows()) ->
  {G.prepare(K.enforce(C.tree(),Requires.rules()),C.inputs(xs,hs)) == entry(1n+S.rows(xs),True{}) : G.Expr}:
  {==}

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
      +test = S.binary(S.SignedLe{},S.Exact{},S.calculate(S.Plus{},False{},S.Exact{},S.word(x),S.word(x)),S.length(S.member(S.Good{r},17n)))
      %ordered(j,r,y,e) : {S.choose(test,measure(j,r,y),S.word(x)) == S.choose(test,_,S.word(x)) : S.Value}
      {==}

def held(c: Nat, old: S.Value, v: S.Value, e: G.Env) -> G.Env:
  G.Bind{0n,v,G.Bind{0n,old,G.Bind{2n,S.word(c),e}}}

def populated(+k: Nat, +c: Nat, +old: S.Value, +v: S.Value, +e: G.Env, ok: Ready(c)) ->
  {G.execute(filled(k,True{}),held(c,old,v,e),S.Exact{}) ==
   G.execute(filled(k,False{}),held(c,old,v,e),S.Exact{}) : S.Value}:
  +tail = held(c,old,v,e)
  +n = S.length(S.member(v,17n))
  +here = carries(c,v,S.word(0n),n,tail)
  +left = G.execute(run(k,True{}),here,S.Exact{})
  +right = G.execute(run(k,False{}),here,S.Exact{})
  sequence(v,S.seq(n,left),S.seq(n,right),
    sequence(n,left,right,equal(k,c,v,S.word(0n),n,tail,ok)))

def output(incoming: S.Value, +e: G.Env) -> S.Value:
  S.bind(S.bind(incoming,+v => G.execute(project(),G.Bind{14n,v,e},S.Exact{})),
    +pair => G.execute(commit(),G.Bind{15n,pair,e},S.Exact{}))

def save(+k: Nat, +c: Nat, +old: S.Value, +v: S.Value, +e: G.Env, ok: Ready(c)) ->
  {G.execute(results(k,True{}),held(c,old,v,e),S.Exact{}) ==
   G.execute(results(k,False{}),held(c,old,v,e),S.Exact{}) : S.Value}:
  +env = held(c,old,v,e)
  +plain = G.execute(filled(k,False{}),env,S.Exact{})
  %Equal.sym(S.Value,G.execute(filled(k,True{}),env,S.Exact{}),plain,populated(k,c,old,v,e,ok)) :
    {output(_,env) == output(plain,env) : S.Value}
  {==}

def resized(+k: Nat, +c: Nat, +old: S.Value, +e: G.Env, ok: Ready(c)) ->
  {G.execute(sized(k,True{}),G.Bind{0n,old,G.Bind{2n,S.word(c),e}},S.Exact{}) ==
   G.execute(sized(k,False{}),G.Bind{0n,old,G.Bind{2n,S.word(c),e}},S.Exact{}) : S.Value}:
  +env : G.Env = G.Bind{0n,old,G.Bind{2n,S.word(c),e}}
  changed(G.execute(resize(),env,S.Exact{}),
    +v => G.execute(results(k,True{}),G.Bind{0n,v,env},S.Exact{}),
    +v => G.execute(results(k,False{}),G.Bind{0n,v,env},S.Exact{}),
    +v => save(k,c,old,v,e,ok))

def cleared(+k: Nat, +c: Nat, +e: G.Env, ok: Ready(c)) ->
  {G.execute(ready(k,True{}),G.Bind{2n,S.word(c),e},S.Exact{}) ==
   G.execute(ready(k,False{}),G.Bind{2n,S.word(c),e},S.Exact{}) : S.Value}:
  +env : G.Env = G.Bind{2n,S.word(c),e}
  +old = G.execute(clear(),env,S.Exact{})
  +seen : G.Env = G.Bind{0n,old,env}
  sequence(old,G.execute(sized(k,True{}),seen,S.Exact{}),
    G.execute(sized(k,False{}),seen,S.Exact{}),resized(k,c,old,e,ok))

def initial(+r: S.Atom) -> G.Env:
  G.Bind{2n,S.word(1024n),G.Bind{1n,S.Good{r},G.Bind{0n,S.Good{r},G.EmptyEnv{}}}}

def input(r: S.Atom) -> G.Env:
  G.Bind{0n,S.Good{r},G.EmptyEnv{}}

def after_width(k: Nat, mark: Bool, r: S.Atom, size: S.Value) -> S.Value:
  S.bind(S.bind(size,+d => S.bind(d,+c => c)),+w =>
    S.bind(w,+v => G.execute(ready(k,mark),G.Bind{2n,v,G.Bind{4n,w,initial(r)}},S.Exact{})))

def planned(+k: Nat, +mark: Bool, +r: S.Atom) ->
  {G.execute(entry(k,mark),input(r),S.Exact{}) == after_width(k,mark,r,measure(k,r,1024n)) : S.Value}:
  %ordered(k,r,1024n,initial(r)) :
    {after_width(k,mark,r,_) == after_width(k,mark,r,measure(k,r,1024n)) : S.Value}
  {==}

def safe(+k: Nat, +r: S.Atom, +c: Nat, size: {measure(k,r,1024n) == S.word(c) : S.Value}, ok: Ready(c)) ->
  {G.execute(entry(k,True{}),input(r),S.Exact{}) == G.execute(entry(k,False{}),input(r),S.Exact{}) : S.Value}:
  +width = measure(k,r,1024n)
  %Equal.sym(S.Value,G.execute(entry(k,True{}),input(r),S.Exact{}),after_width(k,True{},r,width),planned(k,True{},r)) :
    {_ == G.execute(entry(k,False{}),input(r),S.Exact{}) : S.Value}
  %Equal.sym(S.Value,G.execute(entry(k,False{}),input(r),S.Exact{}),after_width(k,False{},r,width),planned(k,False{},r)) :
    {after_width(k,True{},r,width) == _ : S.Value}
  %Equal.sym(S.Value,width,S.word(c),size) :
    {after_width(k,True{},r,_) == after_width(k,False{},r,_) : S.Value}
  cleared(k,c,G.Bind{4n,S.word(c),initial(r)},ok)

def atom(xs: Rows(), hs: Rows()) -> S.Atom:
  S.Field{17n,S.Table{xs},S.Field{37n,S.Table{hs},S.EmptyRecord{}}}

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

def calls(+xs: Rows(), +hs: Rows(), +c: Nat, size: {measure(1n+S.rows(xs),atom(xs,hs),1024n) == S.word(c) : S.Value}, ok: Ready(c)) ->
  {G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(xs,hs),S.Exact{}) == G.eval(C.tree(),C.inputs(xs,hs),S.Exact{}) : S.Value}:
  +k : Nat = 1n+S.rows(xs)
  +r = atom(xs,hs)
  transfer(K.enforce(C.tree(),Requires.rules()),C.tree(),C.inputs(xs,hs),entry(k,True{}),entry(k,False{}),input(r),
    enforced(xs,hs),plain(xs,hs),{==},safe(k,r,c,size,ok))
