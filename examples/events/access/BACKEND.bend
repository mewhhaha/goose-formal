import Base
import ./Capture.bend as C
import ./EventMachine.bend as E
import ./FieldCalls.bend as F
import ./Fields.bend as Y
import ./Goose.bend as G
import ./LAWS.bend as L
import ./LebCall.bend as Call
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def program(+fuel: Nat, +events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat,
            +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat) ->
  {W.emit_with(Target.code(),Target.inputs(events,enabled,code,params,slot,r,d,h,b,k),m,11n,fuel) ==
   E.paths_in(events,enabled,code,params,slot,L.opcode(),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},fuel,k,m) : S.Value}:
  {==}

def captured(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(events,enabled,code,params,slot),S.Modulo{m}) ==
   E.source(events,enabled,code,params,slot,L.opcode()) : S.Value}:
  {==}

def Target.execution(events,enabled,code,params,slot,r,d,h,b,k,m):
  +events = events
  +enabled = enabled
  +code = code
  +params = params
  +slot = slot
  +r = r
  +d = d
  +h = h
  +b = b
  +k = k
  +m = m
  E.link(Target.code(),Target.inputs(events,enabled,code,params,slot,r,d,h,b,k),m,
    E.paths_in(events,enabled,code,params,slot,L.opcode(),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},10n,k,m),
    G.eval(C.tree(),C.inputs(events,enabled,code,params,slot),S.Modulo{m}),E.source(events,enabled,code,params,slot,L.opcode()),
    program(10n,events,enabled,code,params,slot,r,d,h,b,k,m),
    E.completed(events,enabled,code,params,slot,L.opcode(),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},k,m,
      F.all(E.fields(L.opcode(),slot),k,m)),
    captured(events,enabled,code,params,slot,m))
