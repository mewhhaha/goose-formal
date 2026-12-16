import Base
import ./Semantics.bend as S
import ./Model.bend as Model

def row() -> List<&2,Nat>:
  [
    0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,255n,255n,255n,255n,255n,255n,
    255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,
    255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,0n,0n,0n,0n,255n,255n,
    255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,255n,0n,0n,
    0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,
    0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,
    0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,
    0n,0n,0n,0n,0n,0n,0n,0n,0n,0n
  ]

def result(+xs: List<&2,List<&2,Nat>>, t: Nat) -> S.Atom:
  +k = S.shortfall(S.rows(xs),S.requested(S.bits64(t)))
  S.Pair{S.Table{xs},S.Table{S.repeated_rows(k,row())}}

law grow_record:
  for +xs: List<&2,List<&2,Nat>>
  for +t: Nat
  {Model.run(xs,t) == S.Good{result(xs,t)} : S.Value}
