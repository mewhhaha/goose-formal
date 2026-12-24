import Base
import ./Emission.bend as N
import ./EventMachine.bend as E
import ./FieldCalls.bend as F
import ./Fields.bend as Y
import ./LebCall.bend as Call
import ./Semantics.bend as S
import ./Wasm.bend as W

def row() -> W.Slot:
  W.Column{0n, 0n, W.Dword{}, W.Column{4n, 1n, W.Dword{}, W.Column{8n, 2n, W.Byte{}, W.Unknown{}}}}

def fields(layout: W.Slot, events: List<&2, List<&2, Nat>>, +code: List<&2,Nat>, on: Bool, params: Nat, d: Nat, h: Nat, b: Nat, k: Nat) -> W.Slot:
  W.Cell{0n, W.Header{h, W.Rows{d, 9n, W.Reserved{layout}, events}}, W.Cell{4n, W.Flag{on},
    W.Cell{5n, W.Header{k, W.Packed{b, S.count(code), code}}, W.Cell{115n, W.Long{params}, W.Unknown{}}}}}

def after(n: Nat, code: W.Code) -> W.Code:
  match n code:
    case 0n code: code
    case 1n+n W.Step{i,tail}: after(n,tail)
    case 1n+n W.Call{i,a,f,tail}: after(n,tail)
    case _ _: W.End{}

def body(code: W.Code) -> W.Code:
  match code:
    case W.Block{b,_}: b
    case _: W.End{}

def linked(+body: W.Code, +ls: W.Locals, +m: Nat, +run: S.Value, +source: S.Value, +want: S.Value,
           actual: {W.emit_with(body,ls,m,11n,10n) == run : S.Value}, proof: {run == source : S.Value},
           result: {source == want : S.Value}) -> {W.emit(body,ls,m,11n) == want : S.Value}:
  Equal.trans(S.Value,W.emit_with(body,ls,m,11n,10n),run,want,actual,Equal.trans(S.Value,run,source,want,proof,result))

def writes(+t: Nat, +slot: Nat, +k: Nat, +m: Nat) -> Y.Calls(E.fields(t,slot),Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},k,m):
  F.all(E.fields(t,slot),k,m)

def finished_with(+w: Y.Writer, +t: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +k: Nat, +m: Nat,
                  calls: Y.Calls(E.fields(t,slot),w,k,m)) ->
  {E.paths_in(events,on,code,params,slot,t,w,10n,k,m) == E.source(events,on,code,params,slot,t) : S.Value}:
  E.completed(events,on,code,params,slot,t,w,k,m,calls)

# A callee that runs the event writer's steps leaves the summary's rows
# and bytes. The body is an input, so the statement never runs it.
def accessed(+fn: W.Code, +t: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat,
             +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +m: Nat,
             actual: {W.emit_with(fn,W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,fields(row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n,10n) ==
                      E.paths_in(events,on,code,params,slot,t,Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},10n,k,m) : S.Value}) ->
  {W.emit(fn,W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,fields(row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,11n) ==
   N.accessed(events,on,params,code,t,slot) : S.Value}:
  linked(fn,W.SetAt{1n,W.Long{slot},W.SetAt{0n,W.Record{r,0n,fields(row(),events,code,on,params,d,h,b,k)},W.BaseLocals{}}},m,
    E.paths_in(events,on,code,params,slot,t,Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},10n,k,m),
    E.source(events,on,code,params,slot,t),N.accessed(events,on,params,code,t,slot),actual,
    finished_with(Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},t,events,on,code,params,slot,k,m,writes(t,slot,k,m)),
    N.registered(events,on,code,params,slot,t))

# Replace the body of one callee in the caller's own instructions. The
# caller's steps are proved for any body, so they never run it.
def install(code: W.Code, +at: W.Immediate, +fn: W.Code) -> W.Code:
  match code:
    case W.Step{i,tail}: W.Step{i,install(tail,at,fn)}
    case W.Block{body,tail}: W.Block{install(body,at,fn),install(tail,at,fn)}
    case W.IfVoid{yes,tail}: W.IfVoid{yes,install(tail,at,fn)}
    case W.If32{yes,no,tail}: W.If32{yes,no,install(tail,at,fn)}
    case W.Call{+i,n,old,tail}: W.Call{i,n,Bool.pick(W.Code,W.same_index(i,at),fn,old),install(tail,at,fn)}
    case other: other

# The first block after the prologue, and what follows it.
def main_block(code: W.Code) -> W.Code:
  match code:
    case W.Step{i,tail}: main_block(tail)
    case W.IfVoid{yes,tail}: main_block(tail)
    case W.Block{body,tail}: body
    case _: W.End{}

def epilogue(code: W.Code) -> W.Code:
  match code:
    case W.Step{i,tail}: epilogue(tail)
    case W.IfVoid{yes,tail}: epilogue(tail)
    case W.Block{body,tail}: tail
    case _: W.End{}
