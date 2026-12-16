import Base
import ./Bits.bend as B
import ./Event.bend as E
import ./Mask.bend as M
import ./Octet.bend as Octet
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def written(events: List<&2,List<&2,Nat>>, code: List<&2,Nat>, op: Nat) -> S.Value:
  S.table(S.extend_cells(events,[S.Scalar{B.low(32n,S.count(code))},S.Scalar{0n},S.Scalar{op}]))

def bytes(+v: S.Value, +code: List<&2,Nat>, +op: Nat) ->
  {S.apply(~S.pair,v,S.Good{S.Buffer{code,[B.low(8n,op)]}}) ==
   S.apply(~S.pair,v,P.byte(code,S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,op,255n)}))) : S.Value}:
  %P.appended(code,op) : {S.apply(~S.pair,v,_) ==
    S.apply(~S.pair,v,P.byte(code,S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,op,255n)}))) : S.Value}
  {==}

def Target.execution(events,enabled,code,op,r,d,h,b,k,m):
  match enabled:
    case False{}: bytes(S.table(events),code,op)
    case True{}:
      +events = events
      +code = code
      +op = op
      +after = written(events,code,B.low(8n,B.low(32n,op)))
      +src = P.byte(code,S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,op,255n)}))
      %M.lower(8n,24n,op) :
        {S.apply(~S.pair,written(events,code,B.low(8n,B.low(32n,op))),S.Good{S.Buffer{code,[B.low(8n,op)]}}) ==
         S.apply(~S.pair,written(events,code,_),src) : S.Value}
      bytes(after,code,op)
