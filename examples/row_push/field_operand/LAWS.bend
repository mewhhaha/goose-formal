import Base
import ./Signed.bend as Z
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as Model
import ./OperandDecision.bend as D
import ./Requires.bend as R
import ./Semantics.bend as S

def array() -> Bool:
  False{}

def body() -> G.Expr:
  C.body1()

def slot() -> Nat:
  6n

def cursor(n: Nat, +env: G.Env, v: S.Value) -> S.Value:
  Model.walk4(n,G.lookup(env,4n),G.lookup(env,5n),v)

law constructs:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +a: Nat
  for +t: Nat
  for +b: Nat
  for ok: {G.eval(R.entry(),C.inputs(xs,ys,a,t,b),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,ys,a,t,b) == D.result(array(),xs,ys,a,t,b) : S.Value}

# A reference to itself keeps the gate open and has no terminal row.
law cycle:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +a: Nat
  for +t: Nat
  for +b: Nat
  for active: {Cmp.is_lt(Z.compare(t,0n)) == False{} : Bool}
  for reference: {Nat.is_eq(S.cell(S.row_at(ys,t),0n),7n) == True{} : Bool}
  for back: {S.cell(S.row_at(ys,t),1n) == t : Nat}
  {Model.run(xs,ys,a,t,b) == S.Fault{} : S.Value}
