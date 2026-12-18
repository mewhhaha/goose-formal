import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M
import ./Bits.bend as Bit

# A field contributes no storage if it is padding with a nonpositive aux.
def empty(+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_ne(Bit.single(19n,S.cell(row,1n)),0n),Cmp.is_le(Z.compare32(S.cell(row,13n),0n)))

def step(done: Bool, inside: Bool, ok: Bool, rest: S.Value) -> S.Value:
  Bool.pick(S.Value,done,S.bit(True{}),S.within(inside,Bool.pick(S.Value,ok,rest,S.bit(False{}))))

def link(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  D.wide(D.value(xs,i,6n))

def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      step(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),empty(S.row_at(xs,i)),scan(k,xs,link(xs,i)))

def array(+t: List<&2,Nat>) -> Bool:
  +kind = S.cell(t,9n)
  Bool.and(Nat.is_eq(S.cell(t,0n),5n),Bool.and(Bool.or(Nat.is_eq(kind,0n),Nat.is_eq(kind,2n)),Nat.is_eq(S.cell(t,2n),0n)))

def skip(+t: List<&2,Nat>) -> Bool:
  Bool.or(Nat.is_ne(S.cell(t,0n),8n),Bool.or(Cmp.is_lt(Z.compare(S.cell(t,3n),0n)),
    Cmp.is_lt(Z.compare(S.cell(t,7n),0n))))

def classify(zero: Bool, skip: Bool, valid: Bool, variant: Bool, fields: S.Value) -> S.Value:
  Bool.pick(S.Value,zero,S.bit(True{}),Bool.pick(S.Value,skip,S.bit(False{}),
    S.within(valid,Bool.pick(S.Value,variant,fields,S.bit(False{})))))

def lookup(+xs: List<&2,List<&2,Nat>>, +t: List<&2,Nat>, fields: S.Value) -> S.Value:
  +decl = S.cell(t,3n)
  classify(array(t),skip(t),Nat.is_lt(decl,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,decl,2n)),8n),fields)

def start(negative: Bool, inside: Bool, v: S.Value) -> S.Value:
  Bool.pick(S.Value,negative,S.bit(False{}),S.within(inside,v))

# Fixed or limited arrays of length zero always qualify. Other
# candidates must be variants with no storage-bearing fields.
def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  +t = S.row_at(ys,i)
  start(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),lookup(xs,t,scan(1n+S.rows(xs),xs,S.cell(t,4n))))

law layout:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(xs,ys,i) == S.predicate(result(xs,ys,i)) : Maybe<&2,Bool>}
