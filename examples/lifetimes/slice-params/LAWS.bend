import Base
import ./Semantics.bend as S
import ./Cursor32.bend as D
import ./GuardedPath.bend as H
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./GuardedSource.bend as P
import ./Bits.bend as B

def after(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.If{_,_,tail}}: G.Block{tail}
    case _: G.Abort{}

def body() -> G.Expr:
  after(C.tree())

def slot() -> Nat:
  2n

def cursor(n: Nat, +env: G.Env, v: S.Value) -> S.Value:
  M.walk(n,G.lookup(env,0n),G.lookup(env,1n),v)

def tag() -> S.Gate:
  S.TagIs{0n,False{},6n}

def test() -> S.CheckChild:
  S.ViaChild{S.TagIs{0n,False{},7n},1n,False{}}

def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, j: Nat) -> S.Value:
  H.scan(n,xs,ys,D.wide(j),6n,True{},10n,True{},test(),tag(),False{})

def skip(xs: List<&2,List<&2,Nat>>, i: Nat) -> Bool:
  Nat.is_ne(B.masked(64n,D.value(xs,i,1n),16n),0n)

# Except for recursive functions, search for a reference whose element is a slice.
def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  P.start(False{},Nat.is_lt(i,S.rows(xs)),skip(xs,i),
    scan(1n+S.rows(xs),xs,ys,D.value(xs,i,4n)))

law search:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(xs,ys,i) == S.predicate(result(xs,ys,i)) : Maybe<&2,Bool>}
