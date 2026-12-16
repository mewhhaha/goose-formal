import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./NodeWrites.bend as N
import ./Model.bend as Model
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Requires

def kind(types: List<&2,List<&2,Nat>>, field: Nat) -> Nat:
  S.cell(S.row_at(types,field),0n)

# Equality on a reference field uses T_DOTEQ. A negative right operand
# denotes unary minus, whose missing right child stays at -1.
def actual(+op: Nat, k: Nat) -> Nat:
  Bool.pick(Nat,Bool.and(Nat.is_eq(op,37n),Nat.is_eq(k,7n)),19n,op)

def unary(t: Nat, l: Nat, op: Nat) -> List<&2,S.Cell>:
  +none : S.Cell = S.Ones{32n}
  N.fields(18n,t,op,N.low(l),none,none,none,none)

def row(a: Nat, +l: Nat, +r: Nat, +t: Nat) -> List<&2,S.Cell>:
  Bool.pick(List<&2,S.Cell>,Cmp.is_lt(Z.compare(r,0n)),unary(t,l,22n),N.binary(t,a,l,N.low(r)))

law leaf:
  for +xs: List<&2,List<&2,Nat>>
  for +types: List<&2,List<&2,Nat>>
  for +op: Nat
  for +l: Nat
  for +r: Nat
  for +field: Nat
  for +t: Nat
  for ok: {G.eval(Requires.entry(),C.inputs(xs,types,op,l,r,field,t),S.Exact{}) == S.bit(True{}) : S.Value}
  {Model.run(xs,types,op,l,r,field,t) == N.result(xs,row(actual(op,kind(types,field)),l,r,t)) : S.Value}