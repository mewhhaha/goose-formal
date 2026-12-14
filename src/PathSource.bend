import Base
import ./Capture.bend as T
import ./Chains.bend as C
import ./Goose.bend as G
import ./LAWS.bend as A
import ./Links.bend as L
import ./Model.bend as Model
import ./PathComplete.bend as D
import ./Refine.bend as R
import ./Semantics.bend as S

# The same proof applies to a single-table walk regardless of the guard
# and link expression. The source equality below checks the rest of the
# syntax, including the initial value and the absence of an early exit.
def parts(e: G.Expr, test: Bool) -> G.Expr:
  match e:
    case G.Block{G.Let{slot,init,G.Walk{r,t,s,guard,stop,found,load,finish}}}:
      Bool.pick(G.Expr,test,guard,load)
    case _:
      G.Abort{}

def loop(n: Nat) -> G.Expr:
  G.walk(n,2n,parts(T.tree(),True{}),G.Boolean{False{}},G.Abort{},
    parts(T.tree(),False{}),G.Return{G.Name{2n}})

def read(env: G.Env, v: S.Value) -> S.Value:
  G.execute(parts(T.tree(),False{}),G.Bind{2n,v,env},S.Exact{})

def round(+env: G.Env, +v: S.Value, next: S.Value) -> S.Value:
  S.choose(G.execute(parts(T.tree(),True{}),G.Bind{2n,v,env},S.Exact{}),
    S.seq(read(env,v),next),v)

def one(+n: Nat, +env: G.Env, +v: S.Value, p: S.Policy) ->
  {G.execute(loop(1n+n),G.Bind{2n,v,env},p) ==
   round(env,v,G.execute(loop(n),G.Bind{2n,read(env,v),G.Bind{2n,v,env}},p)) : S.Value}:
  match p:
    case S.Exact{}:
      {==}
    case S.Modulo{m}:
      {==}

def translate(n: Nat, +env: G.Env, +v: S.Value, +p: S.Policy) ->
  {G.execute(loop(n),G.Bind{2n,v,env},p) == Model.walk(n,G.lookup(env,0n),G.lookup(env,1n),v) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      %translate(k,G.Bind{2n,v,env},read(env,v),p) :
        {G.execute(loop(1n+k),G.Bind{2n,v,env},p) == round(env,v,_) : S.Value}
      one(k,env,v,p)

def state(n: Nat, xs: List<&2,List<&2,Nat>>, a: Nat, i: Nat) -> S.Value:
  Model.walk(n,S.put(A.field(),S.table(xs),S.blank()),S.word(a),S.word(i))

def source(+xs: List<&2,List<&2,Nat>>, +a: Nat, +p: S.Policy) ->
  {G.eval(T.tree(),T.inputs(xs,a),p) == state(1n+S.rows(xs),xs,a,a) : S.Value}:
  translate(1n+S.rows(xs),T.inputs(xs,a),S.word(a),p)

def translation(+xs: List<&2,List<&2,Nat>>, +a: Nat) ->
  {Model.run(xs,a) == G.eval(T.tree(),T.inputs(xs,a),S.Exact{}) : S.Value}:
  Equal.sym(S.Value,G.eval(T.tree(),T.inputs(xs,a),S.Exact{}),Model.run(xs,a),source(xs,a,S.Exact{}))

def next(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  L.next(xs,A.key(),A.narrow(),i)

def spec(n: Nat, xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  C.follow(n,xs,A.key(),A.narrow(),A.gate(),i)

# The proof for each selector must account for all rows, even those
# where the first read fails or the branch skips the second one.
def StepRule() -> Type:
  @+n:Nat -> @+xs:List<&2,List<&2,Nat>> -> @+a:Nat -> @+i:Nat ->
  {state(n,xs,a,next(xs,i)) == spec(n,xs,next(xs,i)) : S.Value} ->
  {state(1n+n,xs,a,i) == spec(1n+n,xs,i) : S.Value}

def connect(~advance: StepRule(), n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat) ->
  {state(n,xs,a,i) == spec(n,xs,i) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      advance(k,xs,a,i,connect(~advance,k,xs,a,next(xs,i)))

def Resolution(+xs: List<&2,List<&2,Nat>>, i: Nat, v: S.Value) -> Type:
  C.Answer(1n+S.rows(xs),xs,A.key(),A.narrow(),A.gate(),Nil{},i,v)

def resolves(~advance: StepRule(), +xs: List<&2,List<&2,Nat>>, +a: Nat,
             ok: {C.condition(xs,A.key(),A.narrow(),A.gate(),a) == S.bit(True{}) : S.Value}) ->
  Resolution(xs,a,Model.run(xs,a)):
  +n : Nat = 1n+S.rows(xs)
  %Equal.sym(S.Value,Model.run(xs,a),spec(n,xs,a),connect(~advance,n,xs,a,a)) : Resolution(xs,a,_)
  C.finite(xs,A.key(),A.narrow(),A.gate(),a,ok)

def necessary(~advance: StepRule(), +xs: List<&2,List<&2,Nat>>, +a: Nat, ok: R.Defined(Model.run(xs,a))) ->
  {C.condition(xs,A.key(),A.narrow(),A.gate(),a) == S.bit(True{}) : S.Value}:
  D.necessary(xs,A.key(),A.narrow(),A.gate(),a,
    %connect(~advance,1n+S.rows(xs),xs,a,a) : R.Defined(_)
    ok)

def total(xs: List<&2,List<&2,Nat>>, a: Nat, v: S.Value, result: Resolution(xs,a,v)) ->
  (&answer:S.Atom -> {v == S.Good{answer} : S.Value}):
  (ids,j,path,len,end) = result
  (S.Word{j},end)
