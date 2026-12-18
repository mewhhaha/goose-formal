import Base
import ./Semantics.bend as S
import ./Model.bend as M

def drop(n: Nat,v: S.Value) -> S.Value:
  match n v:
    case 0n rest: rest
    case 1n+k S.Good{S.Pair{S.Pair{S.Bit{False{}},data},t}}: drop(k,S.Good{t})
    case _ _: S.Fault{}

def version(v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Pair{S.Pair{S.Bit{False{}},data},t}}: S.Good{data}
    case _: S.Fault{}

law supplied_version:
  for +data: List<&2,Nat>
  {version(drop(1n,M.run(data))) == S.view(data) : S.Value}

# Eight requests precede the entire result of guide_list_topics.
law topics:
  for data: List<&2,Nat>
  {drop(8n,M.run(data)) == M.callee0() : S.Value}
