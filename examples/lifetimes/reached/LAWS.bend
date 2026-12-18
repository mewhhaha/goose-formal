import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M

# The compiler uses a distinguished signed -1 on a miss.
def miss() -> S.Value:
  S.boundary(True{},0n)

def link(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  D.wide(D.value(xs,i,7n))

def place(+k: Nat) -> Bool:
  Bool.or(Nat.is_eq(k,21n),Nat.is_eq(k,22n))

def query(enabled: Bool, inside: Bool, hit: Bool, elem: Nat, +v: S.Value) -> S.Value:
  Bool.pick(S.Value,enabled,S.within(inside,Bool.pick(S.Value,hit,S.word(elem),v)),v)

# Inspect the type of the member or index base. A reference or
# slice returns its element, other types keep walking.
def base(+ys: List<&2,List<&2,Nat>>, +id: Nat, v: S.Value) -> S.Value:
  +i = D.wide(id)
  +kind = D.value(ys,i,0n)
  query(Cmp.is_ge(Z.compare32(id,0n)),Nat.is_lt(i,S.rows(ys)),
    Bool.or(Nat.is_eq(kind,7n),Nat.is_eq(kind,6n)),D.value(ys,i,1n),v)

def descend(place: Bool, neg: Bool, inside: Bool, v: S.Value) -> S.Value:
  Bool.pick(S.Value,Bool.and(place,Bool.not(neg)),S.within(inside,v),miss())

def child(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +i: Nat, v: S.Value) -> S.Value:
  +j = link(xs,i)
  descend(place(D.wide(D.value(xs,i,2n))),Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),Nat.is_lt(j,S.rows(xs)),
    base(ys,D.value(xs,j,10n),v))

# A reference at the original destination is transparent unless
# the caller requested the slot. The kind read precedes the ID test.
def target(+ys: List<&2,List<&2,Nat>>, +id: Nat, slot: Bool, first: Bool, v: S.Value) -> S.Value:
  +k = D.wide(id)
  query(Bool.and(Bool.not(slot),Cmp.is_ge(Z.compare32(id,0n))),Nat.is_lt(k,S.rows(ys)),
    Bool.and(Nat.is_eq(D.value(ys,k,0n),7n),first),D.value(ys,k,1n),v)

def visit(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat, v: S.Value) -> S.Value:
  +id = D.value(xs,i,10n)
  +deref = Bool.and(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Nat.is_eq(D.value(xs,i,0n),23n))
  Bool.pick(S.Value,deref,S.word(D.wide(id)),target(ys,id,slot,Nat.is_eq(i,dst),child(xs,ys,i,v)))

def start(neg: Bool, inside: Bool, v: S.Value) -> S.Value:
  Bool.pick(S.Value,neg,miss(),S.within(inside,v))

def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +dst: Nat, +slot: Bool, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      start(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),visit(xs,ys,dst,slot,i,scan(k,xs,ys,dst,slot,link(xs,i))))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +slot: Bool) -> S.Value:
  scan(1n+S.rows(xs),xs,ys,i,slot,i)

law reached:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for +slot: Bool
  {M.run(xs,ys,i,slot) == result(xs,ys,i,slot) : S.Value}
