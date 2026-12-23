import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as M

# References (TY_REF) pass to the i64 Type.element column.
def gate() -> S.Gate:
  S.TagIs{0n,False{},7n}

def follow(n: Nat, ys: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  S.follow(n,ys,1n,False{},gate(),i)

# After the loop the cursor itself is the answer for an array or a
# slice. A sentinel or any other type gives -1.
def answer(+ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +kind = S.cell(S.row_at(ys,i),0n)
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),S.boundary(True{},0n),
    S.within(Nat.is_lt(i,S.rows(ys)),
      Bool.pick(S.Value,Bool.or(Nat.is_eq(kind,5n),Nat.is_eq(kind,6n)),S.word(i),S.boundary(True{},0n))))

def finish(+ys: List<&2,List<&2,Nat>>, end: S.Value) -> S.Value:
  match end:
    case S.Good{S.Word{i}}: answer(ys,i)
    case _: S.Fault{}

# The signed i32 type of the node starts the walk through the types.
def first(xs: List<&2,List<&2,Nat>>, a: Nat) -> Nat:
  S.link(True{},S.cell(S.row_at(xs,a),10n))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +a: Nat) -> S.Value:
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(a,0n)),S.boundary(True{},0n),
    S.within(Nat.is_lt(a,S.rows(xs)),finish(ys,follow(1n+S.rows(ys),ys,first(xs,a)))))

# Holds for all tables and nodes, including faults and cycles.
law array:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +a: Nat
  {M.run(xs,ys,a) == result(xs,ys,a) : S.Value}
