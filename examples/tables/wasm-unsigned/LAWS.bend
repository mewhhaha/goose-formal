import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Query.bend as Q
import ./Scalar.bend as U
import ./TypeQuery.bend as K
import ./Model.bend as Model

# The Wasm backend treats Boolean and reference values as unsigned
# regardless of flags. Other valid type rows use TF_UNSIGNED.
def boolean() -> K.Rule:
  K.KindIs{2n}

def reference() -> K.Rule:
  K.KindIs{7n}

def flag(xs: List<&2,List<&2,Nat>>, id: Nat) -> Q.Test:
  Q.BitAt{S.cell(S.row_at(xs,id),5n),0n,63n}

def marked(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +n = S.rows(xs)
  Bool.and(K.valid(Z.high(63n,id),Z.high(63n,n),Nat.is_lt(id,n)),Q.matches(flag(xs,id)))

def answer(+xs: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  Bool.or(U.result(xs,id,boolean()),
    Bool.or(U.result(xs,id,reference()),marked(xs,id)))

law unsigned:
  for +xs: List<&2,List<&2,Nat>>
  for +id: Nat
  {Model.run(xs,id) == Some{answer(xs,id)} : Maybe<&2,Bool>}
