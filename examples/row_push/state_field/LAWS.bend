import Base
import ./Semantics.bend as S
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

def name(+frame: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  N.fields(17n,frame,frame,n,n,n,n,S.Scalar{1n})

def member(t: Nat, i: Nat) -> List<&2,S.Cell>:
  +n : S.Cell = S.Ones{32n}
  N.fields(21n,t,0n,N.low(i),n,n,n,n)

# Each member points to its predecessor. The result is the last index.
def rows(+xs: List<&2,List<&2,Nat>>, first: List<&2,S.Cell>, coro: Nat, field: Nat) -> S.Atom:
  +i = S.rows(xs)
  mid = S.extend_cells(S.extend_cells(xs,first),member(coro,i))
  S.Pair{S.Word{2n+i},S.Table{S.extend_cells(mid,member(field,1n+i))}}

def answer(xs: List<&2,List<&2,Nat>>, frame: Nat, coro: Nat, field: Nat) -> S.Atom:
  rows(xs,name(frame),coro,field)

law state_field:
  for +xs: List<&2,List<&2,Nat>>
  for +base: Nat
  for +frame: Nat
  for +coro: Nat
  for +field: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,base,frame,coro,field),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,base,frame,coro,field) == S.Good{answer(xs,frame,coro,field)} : S.Value}
