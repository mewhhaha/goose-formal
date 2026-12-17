import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./ClassPath.bend as H
import ./Cursor32.bend as D

def body() -> G.Expr:
  C.tree()

def slot() -> Nat:
  2n

def cursor(n: Nat, +env: G.Env, v: S.Value) -> S.Value:
  Model.walk(n,G.lookup(env,0n),G.lookup(env,1n),v)

def inputs(zs: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat) -> G.Env:
  C.inputs(zs,xs,ys,i)

# A class root is present exactly when a reachable alternative
# names a root with a nonnegative class_frame.
def scan(n: Nat, zs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, j: Nat) -> S.Value:
  H.scan(n,zs,ys,D.wide(j))

def result(+zs: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),scan(1n+S.rows(ys),zs,ys,D.value(xs,i,0n)))

law search:
  for +zs: List<&2,List<&2,Nat>>
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(zs,xs,ys,i) == S.predicate(result(zs,xs,ys,i)) : Maybe<&2,Bool>}
