import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as M

# A unary dereference (N_UNARY with T_MUL) passes to Node.left.
def gate() -> S.Gate:
  S.Both{S.TagIs{2n,True{},18n},S.TagIs{0n,False{},23n}}

def follow(n: Nat, xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  S.follow(n,xs,7n,True{},gate(),i)

# The statements after the loop use the cursor where the loop stopped.
# A name gives its symbol. A sentinel or any other node gives -1.
def answer(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +row = S.row_at(xs,i)
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),S.boundary(True{},0n),
    S.within(Nat.is_lt(i,S.rows(xs)),
      Bool.pick(S.Value,Nat.is_eq(S.link(True{},S.cell(row,2n)),17n),
        S.word(S.link(True{},S.cell(row,11n))),S.boundary(True{},0n))))

def finish(+xs: List<&2,List<&2,Nat>>, end: S.Value) -> S.Value:
  match end:
    case S.Good{S.Word{i}}: answer(xs,i)
    case _: S.Fault{}

def result(+xs: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  finish(xs,follow(1n+S.rows(xs),xs,i))

# Holds for every table and start, including faults and cycles.
law symbol:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(xs,i) == result(xs,i) : S.Value}
