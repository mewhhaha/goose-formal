import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./Cursor32.bend as D
import ./KeySearch.bend as K
import ./Signed.bend as Z

def child() -> Bool:
  True{}

def after(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.If{_,_,tail}}: G.Block{tail}
    case _: G.Abort{}

def body() -> G.Expr:
  after(C.tree())

def slot() -> Nat:
  3n

def cursor(n: Nat, +env: G.Env, v: S.Value) -> S.Value:
  Model.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),v)

def scan(n: Nat, xs: List<&2,List<&2,Nat>>, key: Nat, j: Nat) -> S.Value:
  K.find(n,xs,key,child(),D.wide(j))

# A negative node returns -1. Otherwise select the right child of the first matching binding.
def result(+xs: List<&2,List<&2,Nat>>, +i: Nat, key: Nat) -> S.Value:
  K.guard(child(),Z.compare(i,0n),
    S.within(Nat.is_lt(i,S.rows(xs)),scan(1n+S.rows(xs),xs,key,D.value(xs,i,4n))))

law search:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  for +key: Nat
  {Model.run(xs,i,key) == result(xs,i,key) : S.Value}
