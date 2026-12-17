import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./Cursor32.bend as D
import ./Diverges.bend as V
import ./Signed.bend as Z
import ./Sentinel.bend as N

def tail(t: G.Expr) -> G.Expr:
  match t:
    case G.Block{G.If{_,_,G.Let{_,_,G.If{_,_,walk}}}}: G.Block{walk}
    case _: G.Abort{}

def body() -> G.Expr:
  tail(C.tree())

def slot() -> Nat:
  7n

def cursor(n: Nat, +env: G.Env, v: S.Value) -> S.Value:
  Model.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),v)

def hit(+table: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> Bool:
  V.selected(row)

def scan(n: Nat, xs: List<&2,List<&2,Nat>>, j: Nat) -> S.Value:
  N.scan(~hit,n,xs,Nil{},6n,True{},D.wide(j),S.bit(True{}),S.bit(False{}))

# The declaration itself is tested first. Its right child starts
# the list of expressions and next links them in evaluation order.
def decide(negative: Bool, inside: Bool, first: Bool, rest: S.Value) -> S.Value:
  S.choose(S.bit(negative),S.bit(False{}),S.within(inside,S.choose(S.bit(first),S.bit(True{}),rest)))

def result(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +row = S.row_at(xs,i)
  decide(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),V.selected(row),
    scan(1n+S.rows(xs),xs,S.cell(row,8n)))

law search:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,i) == S.predicate(result(xs,i)) : Maybe<&2,Bool>}
