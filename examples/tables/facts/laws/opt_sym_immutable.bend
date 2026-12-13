import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./Query.bend as Q
import ./Bits.bend as B
import ./Model.bend as Model

# Both the direct-write and address-taken bits must be clear.
def bit(+n: Nat) -> Bool:
  Bool.and(Bool.not(B.test(1n,n)),Bool.not(B.test(2n,n)))

def field(row: List<&2,Nat>) -> Q.Test:
  Q.Clear{S.cell(row,0n),32n,6n}

def clear(+x: Bool, +y: Bool) ->
  {Nat.is_eq(Z.twice(B.push(x,B.push(y,0n))),0n) == Bool.and(Bool.not(x),Bool.not(y)) : Bool}:
  match x y:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def selected(+row: List<&2,Nat>) ->
  {Q.matches(field(row)) == bit(S.cell(row,0n)) : Bool}:
  +n = S.cell(row,0n)
  clear(B.test(1n,n),B.test(2n,n))

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +size = S.rows(xs)
  Bool.and(K.valid(Z.high(63n,id),Z.high(63n,size),Nat.is_lt(id,size)),bit(S.cell(S.row_at(xs,id),0n)))

law classify:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == Some{answer(xs,id)} : Maybe<&2,Bool>}
