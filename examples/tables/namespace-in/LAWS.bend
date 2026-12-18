import Base
import ./Semantics.bend as S
import ./GuardedPath.bend as H
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M

def body() -> G.Expr:
  C.tree()

def slot() -> Nat:
  2n

def cursor(n: Nat, +env: G.Env, v: S.Value) -> S.Value:
  M.walk(n,G.lookup(env,0n),G.lookup(env,1n),v)

def tag() -> S.Gate:
  S.TagIs{2n,True{},2n}

def test() -> S.CheckChild:
  S.DirectChild{}

def scan(n: Nat, +ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, j: Nat) -> S.Value:
  H.scan(n,xs,ys,j,6n,False{},2n,False{},test(),tag(),True{})

# Return the first symbol whose nonnegative declaration names a namespace, or -1.
def result(+ys: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  scan(1n+S.rows(xs),ys,xs,i)

law search:
  for +ys: List<&2,List<&2,Nat>>
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(ys,xs,i) == result(ys,xs,i) : S.Value}
