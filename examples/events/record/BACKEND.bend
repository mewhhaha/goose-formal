import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def written(events: List<&2,List<&2,Nat>>, code: List<&2,Nat>, op: Nat, arg: Nat) -> S.Value:
  row : List<&2,S.Cell> = [S.Scalar{B.low(32n,S.count(code))},S.Scalar{B.low(32n,arg)},S.Scalar{op}]
  S.table(S.extend_cells(events,row))

def Target.execution(events,enabled,code,op,arg,r,d,h,b,k,m):
  match enabled:
    case False{}: {==}
    case True{}:
      +events = events
      +code = code
      +op = op
      +arg = arg
      %M.lower(8n,24n,op) :
        {written(events,code,B.low(8n,B.low(32n,op)),arg) == written(events,code,_,arg) : S.Value}
      {==}
