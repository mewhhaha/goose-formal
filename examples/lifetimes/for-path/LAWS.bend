import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M
import ./Bits.bend as Bit

def link(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  D.wide(D.value(xs,i,7n))

def place(+k: Nat) -> Bool:
  Bool.or(Nat.is_eq(k,21n),Nat.is_eq(k,22n))

# The address of a field or indexed value can be peeled only
# when its type is known and is not itself a reference.
def base(place: Bool, negative: Bool, inside: Bool, ref: Bool, +i: Nat, v: S.Value) -> S.Value:
  Bool.pick(S.Value,place,Bool.pick(S.Value,negative,S.word(i),
    S.within(inside,Bool.pick(S.Value,ref,S.word(i),v))),S.word(i))

def inspect(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, v: S.Value) -> S.Value:
  +j = link(xs,i)
  +id = D.value(xs,j,10n)
  +k = D.wide(id)
  S.within(Nat.is_lt(j,S.rows(xs)),base(place(D.wide(D.value(xs,j,2n))),Cmp.is_lt(Z.compare32(id,0n)),
    Nat.is_lt(k,S.rows(ys)),Nat.is_eq(D.value(ys,k,0n),7n),i,v))

def synthetic(+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,0n),23n),Nat.is_ne(Bit.single(34n,S.cell(row,1n)),0n))

# A synthetic dereference advances without inspecting the child.
def branch(unary: Bool, neg: Bool, synth: Bool, address: Bool, +i: Nat, direct: S.Value, checked: S.Value) -> S.Value:
  Bool.pick(S.Value,Bool.and(unary,Bool.not(neg)),Bool.pick(S.Value,synth,direct,
    Bool.pick(S.Value,address,checked,S.word(i))),S.word(i))

def start(neg: Bool, inside: Bool, i: Nat, v: S.Value) -> S.Value:
  Bool.pick(S.Value,neg,S.word(i),S.within(inside,v))

def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      +row = S.row_at(xs,i)
      +v = scan(k,xs,ys,link(xs,i))
      start(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),i,
        branch(Nat.is_eq(D.wide(S.cell(row,2n)),18n),Cmp.is_lt(Z.compare32(S.cell(row,7n),0n)),
          synthetic(row),Nat.is_eq(S.cell(row,0n),49n),i,v,inspect(xs,ys,i,v)))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  scan(1n+S.rows(xs),xs,ys,i)

law path:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(xs,ys,i) == result(xs,ys,i) : S.Value}
