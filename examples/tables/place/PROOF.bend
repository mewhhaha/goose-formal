import Base
import ./Capture.bend as T
import ./Chains.bend as C
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Links.bend as L
import ./Model.bend as Model
import ./PathBound.bend as D
import ./PathComplete.bend as E
import ./Refine.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

# Read the five syntactic components from the independent projection.
def part(t: G.Expr, k: Nat) -> G.Expr:
  match t:
    case G.Block{G.Let{slot,initial,G.Walk{r,t,s,test,stop,found,step,finish}}}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _:
      G.Abort{}

def body(k: Nat) -> G.Expr:
  part(T.tree(),k)

def loop(n: Nat) -> G.Expr:
  G.walk(n,2n,body(0n),body(1n),body(2n),body(3n),body(4n))

def read(env: G.Env, v: S.Value) -> S.Value:
  G.execute(body(3n),G.Bind{2n,v,env},S.Exact{})

def round(+env: G.Env, +v: S.Value, next: S.Value) -> S.Value:
  +scope : G.Env = G.Bind{2n,v,env}
  S.choose(G.execute(body(0n),scope,S.Exact{}),
    S.choose(G.execute(body(1n),scope,S.Exact{}),G.execute(body(2n),scope,S.Exact{}),
      S.seq(read(env,v),next)),G.execute(body(4n),scope,S.Exact{}))

def one(+n: Nat, +env: G.Env, +v: S.Value, p: S.Policy) ->
  {G.execute(loop(1n+n),G.Bind{2n,v,env},p) ==
   round(env,v,G.execute(loop(n),G.Bind{2n,read(env,v),G.Bind{2n,v,env}},p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def translate(n: Nat, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(n),G.Bind{2n,v,env},p) == Model.walk(n,G.lookup(env,0n),G.lookup(env,1n),v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      %translate(k,G.Bind{2n,v,env},read(env,v),p) :
        {G.execute(loop(1n+k),G.Bind{2n,v,env},p) == round(env,v,_) : S.Value}
      one(k,env,v,p)

def source(+xs: List<&2,List<&2,Nat>>, +a: Nat, +p: S.Policy) ->
  {G.eval(T.tree(),T.inputs(xs,a),p) == Model.run(xs,a) : S.Value}:
  translate(1n+S.rows(xs),T.inputs(xs,a),S.word(a),p)

def translation(+xs: List<&2,List<&2,Nat>>, +a: Nat) ->
  {Model.run(xs,a) == G.eval(T.tree(),T.inputs(xs,a),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(T.tree(),T.inputs(xs,a),S.Exact{}),Model.run(xs,a),source(xs,a,S.Exact{}))

def next(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  L.next(xs,7n,True{},i)

def path(n: Nat, xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  C.follow(n,xs,7n,True{},Laws.gate(),i)

def project(xs: List<&2,List<&2,Nat>>, v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Word{i}}: S.Good{Laws.result(xs,i)}
    case x: x

def spec(n: Nat, +xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  project(xs,path(n,xs,i))

def state(n: Nat, xs: List<&2,List<&2,Nat>>, a: Nat, i: Nat) -> S.Value:
  Model.walk(n,S.put(4n,S.table(xs),S.blank()),S.word(a),S.word(i))

def pick(+sentinel: Bool, +inside: Bool, +active: Bool, +answer: S.Value, v: S.Value) -> S.Value:
  Bool.pick(S.Value,sentinel,answer,S.within(inside,Bool.pick(S.Value,active,v,answer)))

def selected(+xs: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value,
             sent: Bool, inside: Bool, active: Bool) ->
  {pick(sent,inside,active,S.Good{Laws.result(xs,i)},project(xs,v)) ==
   project(xs,C.select(sent,inside,active,i,v)) : S.Value}:
  match sent inside active:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}

def goal(+sign: Cmp, inside: Bool, +hit: Bool, follow: Bool, sym: Nat, v: S.Value) -> S.Value:
  +no : S.Atom = S.Limit{True{},1n}
  +end = Bool.pick(S.Atom,Cmp.is_lt(sign),no,Bool.pick(S.Atom,hit,S.Word{sym},no))
  pick(Cmp.is_lt(sign),inside,Bool.and(Bool.not(hit),follow),S.Good{end},v)

def tag(row: List<&2,Nat>) -> Nat:
  S.link(True{},S.cell(row,2n))

def symbol(row: List<&2,Nat>) -> Nat:
  S.link(True{},S.cell(row,11n))

def any(+a: Bool, +b: Bool, +c: Bool, +d: Bool) -> Bool:
  Bool.or(Bool.or(Bool.or(a,b),c),d)

def gate(+tag: Nat) -> Bool:
  any(Nat.is_eq(tag,21n),Nat.is_eq(tag,22n),Nat.is_eq(tag,23n),Nat.is_eq(tag,18n))

def decision(+xs: List<&2,List<&2,Nat>>, +i: Nat, v: S.Value) -> S.Value:
  +r = S.row_at(xs,i)
  goal(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(tag(r),17n),gate(tag(r)),symbol(r),v)

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value,
            ih: {v == spec(n,xs,next(xs,i)) : S.Value}) ->
  {decision(xs,i,v) == spec(1n+n,xs,i) : S.Value}:
  %Equal.sym(S.Value,v,spec(n,xs,next(xs,i)),ih) :
    {decision(xs,i,_) == spec(1n+n,xs,i) : S.Value}
  selected(xs,i,path(n,xs,next(xs,i)),Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),
    S.follows(Laws.gate(),i,S.row_at(xs,i)))

def disj(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},x,y)

def joined(a: Bool, b: Bool, c: Bool, d: Bool) -> S.Value:
  disj(disj(disj(S.bit(a),S.bit(b)),S.bit(c)),S.bit(d))

def split(hit: Bool, a: Bool, b: Bool, c: Bool, d: Bool, +sym: Nat, +again: S.Value) ->
  {S.choose(S.choose(S.bit(hit),S.bit(True{}),S.invert(joined(a,b,c,d))),
    S.choose(S.bit(hit),S.word(sym),S.boundary(True{},1n)),again) ==
   goal(EQ{},True{},hit,any(a,b,c,d),sym,again) : S.Value}:
  match hit a b c d:
    case True{} _ _ _ _: {==}
    case False{} True{} _ _ _: {==}
    case False{} False{} True{} _ _: {==}
    case False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{}: {==}

def is_tag(v: S.Value, x: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v,2n)),S.word(x))

def stop(+v: S.Value) -> S.Value:
  S.choose(is_tag(v,17n),S.bit(True{}),S.invert(
    disj(disj(disj(is_tag(v,21n),is_tag(v,22n)),is_tag(v,23n)),is_tag(v,18n))))

def answer(+v: S.Value) -> S.Value:
  S.choose(is_tag(v,17n),S.widen32(S.member(v,11n)),S.boundary(True{},1n))

def load(v: S.Value) -> S.Value:
  S.widen32(S.member(v,7n))

def branch(+row: S.Value, f: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(S.bind(row,+x => stop(x)),S.bind(row,+x => answer(x)),S.bind(S.bind(row,+x => load(x)),f))

def compare(sign: Cmp, inside: Bool, +r: List<&2,Nat>, f: @+v:S.Value -> S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),branch(S.within(inside,S.Good{S.Row{r}}),f),S.boundary(True{},1n)) ==
   goal(sign,inside,Nat.is_eq(tag(r),17n),gate(tag(r)),symbol(r),
     f(S.word(S.link(True{},S.cell(r,7n))))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      +k = tag(r)
      split(Nat.is_eq(k,17n),Nat.is_eq(k,21n),Nat.is_eq(k,22n),Nat.is_eq(k,23n),Nat.is_eq(k,18n),
        symbol(r),f(S.word(S.link(True{},S.cell(r,7n)))))
    case GT{} True{}:
      +k = tag(r)
      split(Nat.is_eq(k,17n),Nat.is_eq(k,21n),Nat.is_eq(k,22n),Nat.is_eq(k,23n),Nat.is_eq(k,18n),
        symbol(r),f(S.word(S.link(True{},S.cell(r,7n)))))

def connect(n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat) ->
  {state(n,xs,a,i) == spec(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +j = next(xs,i)
      %advance(k,xs,i,state(k,xs,a,j),connect(k,xs,a,j)) :
        {state(1n+k,xs,a,i) == _ : S.Value}
      compare(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i),
        +v => Model.walk(k,S.put(4n,S.table(xs),S.blank()),S.word(a),v))

def defined(xs: List<&2,List<&2,Nat>>, v: S.Value, ok: R.Defined(project(xs,v))) -> R.Defined(v):
  match v:
    case S.Fault{}: ok
    case S.Good{x}: Unit{}

def mapped(+xs: List<&2,List<&2,Nat>>, +v: S.Value, +w: S.Value, eq: {v == w : S.Value}) ->
  {project(xs,v) == project(xs,w) : S.Value}:
  %eq : {project(xs,v) == project(xs,_) : S.Value}
  {==}

def resolved(+xs: List<&2,List<&2,Nat>>, +i: Nat,
             result: C.Answer(1n+S.rows(xs),xs,7n,True{},Laws.gate(),Nil{},i,path(1n+S.rows(xs),xs,i))) ->
  (&ids:List<&2,Nat> -> &j:Nat ->
    C.Path(ids,xs,7n,True{},Laws.gate(),Nil{},i,j) & Z.Below(S.count(ids),1n+S.rows(xs)) &
    {Model.run(xs,i) == S.Good{Laws.result(xs,j)} : S.Value}):
  (ids,+j,proof,len,end) = result
  +n : Nat = 1n+S.rows(xs)
  (ids,j,proof,len,
    %mapped(xs,path(n,xs,i),S.word(j),end) :
      {Model.run(xs,i) == _ : S.Value}
    connect(n,xs,i,i))

def Laws.resolves(xs,i,ok):
  +xs = xs
  +i = i
  resolved(xs,i,C.finite(xs,7n,True{},Laws.gate(),i,ok))

def Laws.necessary(xs,i,ok):
  +xs = xs
  +i = i
  +n : Nat = 1n+S.rows(xs)
  E.necessary(xs,7n,True{},Laws.gate(),i,defined(xs,path(n,xs,i),
    %connect(n,xs,i,i) : R.Defined(_)
    ok))

def bounded(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat,
            bound: D.Cutoff(S.rows(xs),n,path(n,xs,i),path(1n+S.rows(xs),xs,i))) ->
  D.Cutoff(S.rows(xs),n,state(n,xs,i,i),Model.run(xs,i)):
  (small,large) = bound
  +m : Nat = 1n+S.rows(xs)
  +v = path(n,xs,i)
  +w = path(m,xs,i)
  D.transfer(S.rows(xs),n,state(n,xs,i,i),Model.run(xs,i),project(xs,v),project(xs,w),
    connect(n,xs,i,i),connect(m,xs,i,i),
    (ok => mapped(xs,v,w,small(defined(xs,v,ok))),room => mapped(xs,v,w,large(room))))

def Laws.cutoff(n,xs,i):
  +xs = xs
  +i = i
  +n = n
  bounded(n,xs,i,D.cutoff(n,xs,7n,True{},Laws.gate(),i))

def total(+xs: List<&2,List<&2,Nat>>, +i: Nat,
          result: (&ids:List<&2,Nat> -> &j:Nat ->
            C.Path(ids,xs,7n,True{},Laws.gate(),Nil{},i,j) & Z.Below(S.count(ids),1n+S.rows(xs)) &
            {Model.run(xs,i) == S.Good{Laws.result(xs,j)} : S.Value})) ->
  (&answer:S.Atom -> {Model.run(xs,i) == S.Good{answer} : S.Value}):
  (ids,j,proof,len,end) = result
  (Laws.result(xs,j),end)

def Safety.total(xs,a,ok):
  +xs = xs
  +a = a
  total(xs,a,Laws.resolves(xs,a,ok))

# A member followed by a name whose unused link points back to itself.
def Safety.satisfiable():
  ([[0n,0n,21n,0n,0n,0n,0n,1n],[0n,0n,17n,0n,0n,0n,0n,1n,0n,0n,0n,42n]],0n,{==})
