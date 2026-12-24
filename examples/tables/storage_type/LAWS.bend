import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as M

# References (TY_REF) pass to the i64 Type.element column.
def gate() -> S.Gate:
  S.TagIs{0n,False{},7n}

def follow(n: Nat, ys: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  S.follow(n,ys,1n,False{},gate(),i)

# The four signed i32 columns of a node, and its token kind.
def kind(row: List<&2,Nat>) -> Nat:
  S.link(True{},S.cell(row,2n))

def left(row: List<&2,Nat>) -> Nat:
  S.link(True{},S.cell(row,7n))

def type_of(row: List<&2,Nat>) -> Nat:
  S.link(True{},S.cell(row,10n))

def symbol(row: List<&2,Nat>) -> Nat:
  S.link(True{},S.cell(row,11n))

# The symbol is tested as an i32, before it is widened to an index.
def present(row: List<&2,Nat>) -> Bool:
  Cmp.is_ge(Z.compare32(S.cell(row,11n),0n))

def element(ys: List<&2,List<&2,Nat>>, i: Nat) -> S.Value:
  S.word(S.cell(S.row_at(ys,i),1n))

# A reference gives its element. Anything else keeps the type of the node.
def pointee(+ys: List<&2,List<&2,Nat>>, +c: Nat, +own: S.Value) -> S.Value:
  +i = S.link(True{},c)
  Bool.pick(S.Value,Cmp.is_ge(Z.compare32(c,0n)),
    S.within(Nat.is_lt(i,S.rows(ys)),
      Bool.pick(S.Value,Nat.is_eq(S.cell(S.row_at(ys,i),0n),7n),element(ys,i),own)),own)

# A dereference (N_UNARY with T_MUL) reads the type of its operand.
def otherwise(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> S.Value:
  +own = S.word(type_of(row))
  Bool.pick(S.Value,Bool.and(Nat.is_eq(kind(row),18n),Nat.is_eq(S.cell(row,0n),23n)),
    S.within(Nat.is_lt(left(row),S.rows(xs)),pointee(ys,S.cell(S.row_at(xs,left(row)),10n),own)),own)

# Where the walk through the references stops, an array or a slice gives
# its element. After a sentinel or another type, the later tests run.
def answer(+ys: List<&2,List<&2,Nat>>, +i: Nat, +later: S.Value) -> S.Value:
  +k = S.cell(S.row_at(ys,i),0n)
  Bool.pick(S.Value,Cmp.is_lt(Z.compare(i,0n)),later,
    S.within(Nat.is_lt(i,S.rows(ys)),
      Bool.pick(S.Value,Bool.or(Nat.is_eq(k,5n),Nat.is_eq(k,6n)),element(ys,i),later)))

def finish(+ys: List<&2,List<&2,Nat>>, end: S.Value, +later: S.Value) -> S.Value:
  match end:
    case S.Good{S.Word{i}}: answer(ys,i,later)
    case _: S.Fault{}

def element_type(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> S.Value:
  S.within(Nat.is_lt(left(row),S.rows(xs)),
    finish(ys,follow(1n+S.rows(ys),ys,type_of(S.row_at(xs,left(row)))),otherwise(xs,ys,row)))

def named(+zs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(zs)),element(zs,i))

def field(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),S.word(type_of(S.row_at(xs,i))))

def storage(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> S.Value:
  +sym = symbol(row)
  Bool.pick(S.Value,Bool.and(Bool.and(Nat.is_eq(kind(row),17n),present(row)),Cmp.is_lt(Z.compare(sym,S.rows(zs)))),named(zs,sym),
    Bool.pick(S.Value,Bool.and(Nat.is_eq(kind(row),21n),present(row)),field(xs,sym),
      Bool.pick(S.Value,Nat.is_eq(kind(row),22n),element_type(xs,ys,row),otherwise(xs,ys,row))))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +a: Nat) -> S.Value:
  S.within(Nat.is_lt(a,S.rows(xs)),storage(xs,ys,zs,S.row_at(xs,a)))

# Holds for all tables and nodes, including faults and cycles.
law storage_type:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +zs: List<&2,List<&2,Nat>>
  for +a: Nat
  {M.run(xs,ys,zs,a) == result(xs,ys,zs,a) : S.Value}
