import Base
import ./Append.bend as A
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def pushed(+bindings: List<&2,List<&2,Nat>>, +token: Nat, +type_name: Bool) -> S.Value:
  S.put(0n,S.table(S.extend_cells(bindings,L.hidden(token,type_name))),S.blank())

def Target.execution(bindings,token,type_name,record,data0,m):
  match bindings token type_name:
    case +xs +t True{}: A.appended(S.rows(xs),pushed(xs,t,True{}))
    case +xs +t False{}: A.appended(S.rows(xs),pushed(xs,t,False{}))
