import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as Model

# A single negative ID rejects the pair before either read, even
# when the other ID is past the end. Otherwise both rows are required.
def missing(a: Bool, b: Bool) -> S.Value:
  S.choose(S.bit(a),S.bit(True{}),S.bit(b))

def allowed(a: Bool, b: Bool, x: Bool, y: Bool) -> S.Value:
  S.binary(S.Or{},S.Exact{},missing(a,b),S.choose(S.bit(x),S.bit(y),S.bit(False{})))

def equal(+left: List<&2,Nat>, +right: List<&2,Nat>) -> Bool:
  header = Nat.is_eq(S.cell(left,1n), S.cell(right,1n))
  ty = Nat.is_eq(S.cell(left,0n), S.cell(right,0n))
  Bool.and(header,ty)

def absent(id: Nat) -> Bool:
  Cmp.is_lt(Z.compare(id,0n))

def same(a: Bool, b: Bool, left: List<&2,Nat>, right: List<&2,Nat>) -> Bool:
  Bool.and(Bool.not(Bool.or(a,b)),equal(left,right))

def answer(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat) -> Bool:
  same(absent(a),absent(b),S.row_at(xs,a),S.row_at(xs,b))

law same_destination:
  for +xs: List<&2,List<&2,Nat>>
  for +a: Nat
  for +b: Nat
  for valid: {allowed(absent(a),absent(b),Nat.is_lt(a,S.rows(xs)),Nat.is_lt(b,S.rows(xs))) ==
    S.bit(True{}) : S.Value}
  {Model.run(xs,a,b) == Some{answer(xs,a,b)} : Maybe<&2,Bool>}
