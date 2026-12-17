import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Visit.bend as V

def body() -> G.Expr:
  C.body1()

def slot() -> Nat:
  4n

def cursor(n: Nat, +env: G.Env, v: S.Value) -> S.Value:
  Model.walk1(n,G.lookup(env,2n),G.lookup(env,3n),v)

def inputs(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> G.Env:
  G.Bind{3n,S.word(i),G.Bind{2n,S.Good{V.owner(xs,ys)},C.inputs(xs,ys,i)}}

law effect:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,ys,i) == V.result(xs,ys,i) : S.Value}

# A missing hit and a self-link must exhaust any row budget.
law cycle:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  {Model.run([0n,0n] <> xs,ys,0n) == S.Fault{} : S.Value}
