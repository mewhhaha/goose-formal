import Base
import ./Model.bend as Model
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K

def packed() -> List<&2,Nat>:
  [103n,95n,112n,97n,99n,107n,101n,100n,95n,108n,111n,97n,100n,95n]

def normal() -> List<&2,Nat>:
  [103n,95n,108n,111n,97n,100n,95n]

def rule(+row: List<&2,Nat>) -> K.Rule:
  K.BothOf{K.BothOf{K.KindIs{7n},K.Read{Q.Nonnegative{S.cell(row,11n)}}},
    K.Read{Q.EqualTo{S.cell(row,11n),0n}}}

def result(b: Bool) -> S.Atom:
  Bool.pick(S.Atom,b,S.View{0n,14n,packed()},S.View{0n,7n,normal()})

# Only an in-range reference with zero length storage selects g_packed_load_.
# All other inputs, including a negative or missing type, select g_load_.
def select(+data: List<&2,List<&2,Nat>>, +id: Nat) -> Bool:
  +size = S.rows(data)
  +row = S.row_at(data,id)
  K.decision(Z.high(63n,id),Z.high(63n,size),Nat.is_lt(id,size),rule(row),S.cell(row,0n))

law exact_text:
  for +xs: List<&2,List<&2,Nat>>
  for +i: Nat
  {Model.run(xs,i) == S.Good{result(select(xs,i))} : S.Value}
