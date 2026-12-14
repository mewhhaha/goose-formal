import Base
import ./Capture.bend as T
import ./Chains.bend as C
import ./Goose.bend as G
import ./LAWS.bend as A
import ./Links.bend as L
import ./Model.bend as Model
import ./PathComplete.bend as D
import ./PathBound.bend as B
import ./PathLoop.bend as U
import ./Refine.bend as R
import ./Semantics.bend as S

def state(n: Nat, xs: List<&2,List<&2,Nat>>, a: Nat, i: Nat) -> S.Value:
  Model.walk(n,S.put(A.field(),S.table(xs),S.blank()),S.word(a),S.word(i))

def source(+xs: List<&2,List<&2,Nat>>, +a: Nat, +p: S.Policy) ->
  {G.eval(T.tree(),T.inputs(xs,a),p) == state(1n+S.rows(xs),xs,a,a) : S.Value}:
  U.translate(1n+S.rows(xs),T.inputs(xs,a),S.word(a),p)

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

def cutoff(~rule: StepRule(), +n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat) ->
  B.Cutoff(S.rows(xs),n,state(n,xs,a,a),Model.run(xs,a)):
  +m : Nat = 1n+S.rows(xs)
  B.transfer(S.rows(xs),n,state(n,xs,a,a),Model.run(xs,a),spec(n,xs,a),spec(m,xs,a),
    connect(~rule,n,xs,a,a),connect(~rule,m,xs,a,a),B.cutoff(n,xs,A.key(),A.narrow(),A.gate(),a))
