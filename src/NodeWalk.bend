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

def tag(row: List<&2,Nat>) -> Nat:
  S.link(True{},S.cell(row,2n))


# A selector proof connects one real source step to the path rule, for
# arbitrary indices and remaining fuel. The result can project a symbol
# from the terminal row or classify its node kind.
def decision(+xs: List<&2,List<&2,Nat>>, +i: Nat, v: S.Value) -> S.Value:
  pick(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),S.follows(Laws.gate(),i,S.row_at(xs,i)),
    S.Good{Laws.result(xs,i)},v)

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value,
            ih: {v == spec(n,xs,next(xs,i)) : S.Value}) ->
  {decision(xs,i,v) == spec(1n+n,xs,i) : S.Value}:
  %Equal.sym(S.Value,v,spec(n,xs,next(xs,i)),ih) :
    {decision(xs,i,_) == spec(1n+n,xs,i) : S.Value}
  selected(xs,i,path(n,xs,next(xs,i)),Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),
    S.follows(Laws.gate(),i,S.row_at(xs,i)))

def disj(x: S.Value, y: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},x,y)

def is_tag(v: S.Value, x: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.widen32(S.member(v,2n)),S.word(x))

def load(v: S.Value) -> S.Value:
  S.widen32(S.member(v,7n))

def StepRule() -> Type:
  @+n:Nat -> @+xs:List<&2,List<&2,Nat>> -> @+a:Nat -> @+i:Nat ->
  {state(1n+n,xs,a,i) == decision(xs,i,state(n,xs,a,next(xs,i))) : S.Value}

def connect(~step: StepRule(), n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat) ->
  {state(n,xs,a,i) == spec(n,xs,i) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++k:
      +j = next(xs,i)
      %advance(k,xs,i,state(k,xs,a,j),connect(~step,k,xs,a,j)) :
        {state(1n+k,xs,a,i) == _ : S.Value}
      step(k,xs,a,i)

def defined(xs: List<&2,List<&2,Nat>>, v: S.Value, ok: R.Defined(project(xs,v))) -> R.Defined(v):
  match v:
    case S.Fault{}: ok
    case S.Good{x}: Unit{}

def mapped(+xs: List<&2,List<&2,Nat>>, +v: S.Value, +w: S.Value, eq: {v == w : S.Value}) ->
  {project(xs,v) == project(xs,w) : S.Value}:
  %eq : {project(xs,v) == project(xs,_) : S.Value}
  {==}

def resolved(~step: StepRule(), +xs: List<&2,List<&2,Nat>>, +i: Nat,
             result: C.Answer(1n+S.rows(xs),xs,7n,True{},Laws.gate(),Nil{},i,path(1n+S.rows(xs),xs,i))) ->
  (&ids:List<&2,Nat> -> &j:Nat ->
    C.Path(ids,xs,7n,True{},Laws.gate(),Nil{},i,j) & Z.Below(S.count(ids),1n+S.rows(xs)) &
    {Model.run(xs,i) == S.Good{Laws.result(xs,j)} : S.Value}):
  (ids,+j,proof,len,end) = result
  +n : Nat = 1n+S.rows(xs)
  (ids,j,proof,len,
    %mapped(xs,path(n,xs,i),S.word(j),end) :
      {Model.run(xs,i) == _ : S.Value}
    connect(~step,n,xs,i,i))

def resolves(~step: StepRule(), +xs: List<&2,List<&2,Nat>>, +i: Nat,
             ok: {C.condition(xs,7n,True{},Laws.gate(),i) == S.bit(True{}) : S.Value}) ->
  (&ids:List<&2,Nat> -> &j:Nat ->
    C.Path(ids,xs,7n,True{},Laws.gate(),Nil{},i,j) & Z.Below(S.count(ids),1n+S.rows(xs)) &
    {Model.run(xs,i) == S.Good{Laws.result(xs,j)} : S.Value}):
  resolved(~step,xs,i,C.finite(xs,7n,True{},Laws.gate(),i,ok))

def necessary(~step: StepRule(), +xs: List<&2,List<&2,Nat>>, +i: Nat, ok: R.Defined(Model.run(xs,i))) ->
  {C.condition(xs,7n,True{},Laws.gate(),i) == S.bit(True{}) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  E.necessary(xs,7n,True{},Laws.gate(),i,defined(xs,path(n,xs,i),
    %connect(~step,n,xs,i,i) : R.Defined(_)
    ok))

def bounded(~step: StepRule(), +n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat,
            bound: D.Cutoff(S.rows(xs),n,path(n,xs,i),path(1n+S.rows(xs),xs,i))) ->
  D.Cutoff(S.rows(xs),n,state(n,xs,i,i),Model.run(xs,i)):
  (small,large) = bound
  +m : Nat = 1n+S.rows(xs)
  +v = path(n,xs,i)
  +w = path(m,xs,i)
  D.transfer(S.rows(xs),n,state(n,xs,i,i),Model.run(xs,i),project(xs,v),project(xs,w),
    connect(~step,n,xs,i,i),connect(~step,m,xs,i,i),
    (ok => mapped(xs,v,w,small(defined(xs,v,ok))),room => mapped(xs,v,w,large(room))))

def cutoff(~step: StepRule(), +n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  D.Cutoff(S.rows(xs),n,state(n,xs,i,i),Model.run(xs,i)):
  bounded(~step,n,xs,i,D.cutoff(n,xs,7n,True{},Laws.gate(),i))

def total(+xs: List<&2,List<&2,Nat>>, +i: Nat,
          result: (&ids:List<&2,Nat> -> &j:Nat ->
            C.Path(ids,xs,7n,True{},Laws.gate(),Nil{},i,j) & Z.Below(S.count(ids),1n+S.rows(xs)) &
            {Model.run(xs,i) == S.Good{Laws.result(xs,j)} : S.Value})) ->
  (&answer:S.Atom -> {Model.run(xs,i) == S.Good{answer} : S.Value}):
  (ids,j,proof,len,end) = result
  (Laws.result(xs,j),end)
