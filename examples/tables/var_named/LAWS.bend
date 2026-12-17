import Base
import ./Signed.bend as Z
import ./Capture.bend as C
import ./Goose.bend as G
import ./LinearDecision.bend as D
import ./Model.bend as Model
import ./Semantics.bend as S

def storage() -> Bool:
  False{}

def body() -> G.Expr:
  C.body1()

def slot() -> Nat:
  5n

def cursor(n: Nat, +env: G.Env, v: S.Value) -> S.Value:
  Model.walk2(n,G.lookup(env,3n),G.lookup(env,4n),v)

def run(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  Model.run(xs,ys,zs,i)

law decision:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +zs: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,ys,zs,i) == D.result(storage(),xs,ys,zs,i) : S.Value}

law cycle:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +zs: List<&2,List<&2,Nat>>
  for +i: Nat
  for active: {S.stops(D.gate(),Z.compare(i,0n)) == False{} : Bool}
  for take: {S.follows(S.row_gate(D.gate()),i,S.row_at(xs,i)) == True{} : Bool}
  for back: {S.link(True{},S.cell(S.row_at(xs,i),7n)) == i : Nat}
  {Model.run(xs,ys,zs,i) == S.Fault{} : S.Value}
