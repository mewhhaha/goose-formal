import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./GuardedPath.bend as H
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./GuardedSource.bend as P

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
  S.TagIs{2n,True{},57n}

def test() -> S.CheckChild:
  S.DirectChild{}

def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, j: Nat) -> S.Value:
  H.scan(n,xs,xs,D.wide(j),6n,True{},8n,True{},test(),tag(),False{})

def skip(xs: List<&2,List<&2,Nat>>, i: Nat) -> Bool:
  Nat.is_ne(D.wide(D.value(xs,i,2n)),26n)

# A record contains self if a binding has a nonnegative right child tagged N_SELF.
def result(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  P.start(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),skip(xs,i),
    scan(1n+S.rows(xs),xs,D.value(xs,i,4n)))

law search:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(xs,i) == S.predicate(result(xs,i)) : Maybe<&2,Bool>}
