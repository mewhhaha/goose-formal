import Base
import ./Emission.bend as N
import ./EmissionMachine.bend as H
import ./EventMachine.bend as E
import ./FieldCalls.bend as F
import ./Fields.bend as Y
import ./LebCall.bend as Call
import ./Semantics.bend as S
import ./Wasm.bend as W

# cg_get and the like, called by themselves: the event and the bytes
# follow from the paths of their exact code. The number writer has
# extra + 9 bytes of stack there. Its type is spelled out, because Bend
# runs the writer when it has to unfold a name for it.
def input(events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, params: Nat, slot: Nat, r: Nat, d: Nat, h: Nat, b: Nat, k: Nat) -> W.Locals:
  W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,H.fields(H.row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}}

# The arguments and the results stay opaque while the steps are joined.
def linked(+fn: W.Code, +ls: W.Locals, +m: Nat, +paths: S.Value, +source: S.Value, +to: S.Value,
           actual: {W.emit_with(fn,ls,m,11n,10n) == paths : S.Value}, proof: {paths == source : S.Value}, result: {source == to : S.Value}) ->
  {W.emit(fn,ls,m,11n) == to : S.Value}:
  Equal.trans(S.Value,W.emit_with(fn,ls,m,11n,10n),paths,to,actual,Equal.trans(S.Value,paths,source,to,proof,result))

# The writer stays opaque while the paths are put together.
def followed(+fn: W.Code, +w: Y.Writer, +t: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat,
             +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat,
             actual: {W.emit_with(fn,input(events,on,code,params,slot,r,d,h,b,k),m,11n,10n) == E.paths_in(events,on,code,params,slot,t,w,10n,k,m) : S.Value},
             calls: Y.Calls(E.fields(t,slot),w,k,m)) ->
  {W.emit(fn,input(events,on,code,params,slot,r,d,h,b,k),m,11n) == N.accessed(events,on,params,code,t,slot) : S.Value}:
  linked(fn,input(events,on,code,params,slot,r,d,h,b,k),m,E.paths_in(events,on,code,params,slot,t,w,10n,k,m),E.source(events,on,code,params,slot,t),
    N.accessed(events,on,params,code,t,slot),actual,E.completed(events,on,code,params,slot,t,w,k,m,calls),N.registered(events,on,code,params,slot,t))

def accessed(+extra: Nat, +fn: W.Code, +t: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat,
             +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat,
             actual: {W.emit_with(fn,input(events,on,code,params,slot,r,d,h,b,k),m,11n,10n) == E.paths_in(events,on,code,params,slot,t,Y.Procedure{Call.code(),9n+extra,W.BaseLocals{}},10n,k,m) : S.Value}) ->
  {W.emit(fn,input(events,on,code,params,slot,r,d,h,b,k),m,11n) == N.accessed(events,on,params,code,t,slot) : S.Value}:
  followed(fn,Y.Procedure{Call.code(),9n+extra,W.BaseLocals{}},t,events,on,code,params,slot,r,d,h,b,k,m,actual,F.all_at(extra,W.BaseLocals{},E.fields(t,slot),k,m))
