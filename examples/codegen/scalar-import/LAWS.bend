import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M
import ./TypeQuery.bend as K

# A missing type is unknown. A scalar parameter is an int, a float
# or a bool. A reference also qualifies if it has no stored length
# and points directly to one of those scalar types.
def scalar(+k: Nat) -> Bool:
  Bool.or(Nat.is_eq(k,3n),Bool.or(Nat.is_eq(k,4n),Nat.is_eq(k,2n)))

def eligible(+id: Nat, +size: Nat) -> Bool:
  K.valid(Z.high(63n,id),Z.high(63n,size),Nat.is_lt(id,size))

def kind(+ys: List<&2,List<&2,Nat>>, +id: Nat) -> Nat:
  Bool.pick(Nat,eligible(id,S.rows(ys)),D.value(ys,id,0n),0n)

def accept(+tag: Nat, unsized: Bool, elem: Nat) -> Bool:
  Bool.or(scalar(tag),Bool.and(Nat.is_eq(tag,7n),Bool.and(unsized,scalar(elem))))

def parameter(+ys: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  accept(kind(ys,id),Cmp.is_lt(Z.compare(D.value(ys,id,11n),0n)),kind(ys,D.value(ys,id,1n)))

def step(done: Bool, inside: Bool, valid: Bool, rest: S.Value) -> S.Value:
  Bool.pick(S.Value,done,S.bit(True{}),S.within(inside,Bool.pick(S.Value,valid,rest,S.bit(False{}))))

def link(xs: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.value(xs,D.wide(j),6n)

def id(xs: List<&2,List<&2,Nat>>, j: Nat) -> Nat:
  D.wide(D.value(xs,D.wide(j),10n))

def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      step(Cmp.is_lt(Z.compare32(j,0n)),Nat.is_lt(D.wide(j),S.rows(xs)),
        parameter(ys,id(xs,j)),scan(k,xs,ys,link(xs,j)))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(xs)),scan(1n+S.rows(xs),xs,ys,D.value(xs,i,4n)))

law imports:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(xs,ys,i) == S.predicate(result(xs,ys,i)) : Maybe<&2,Bool>}
