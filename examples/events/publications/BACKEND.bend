import Base
import ./Allocation.bend as A
import ./Capture.bend as C
import ./Emission.bend as N
import ./EmissionMachine.bend as H
import ./EventMachine.bend as E
import ./EventReturn.bend as D
import ./FieldCalls.bend as F
import ./Fields.bend as Y
import ./Goose.bend as G
import ./LAWS.bend as L
import ./LebCall.bend as Call
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def saver() -> W.Code:
  Target.callee1891()

def program(+save: W.Code) -> W.Code:
  H.install(Target.code(),W.Groups{99n,14n},save)

def table(rows: W.Slot, data: Nat, header: Nat, +events: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Header{header,W.Rows{data,9n,rows,events}}

def types(layout: W.Slot, data: Nat, header: Nat, locals: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Header{header,W.Rows{data,8n,layout,locals}}

def width() -> W.Slot:
  W.Reserved{W.Column{0n,0n,W.Word{},W.Unknown{}}}

def fields(rows: W.Slot, layout: W.Slot, +events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, locals: List<&2,List<&2,Nat>>, params: Nat,
           d: Nat, h: Nat, b: Nat, k: Nat, p: Nat, q: Nat) -> W.Slot:
  W.Cell{0n,table(rows,d,h,events),W.Cell{4n,W.Flag{on},W.Cell{5n,W.Header{k,W.Packed{b,S.count(code),code}},
    W.Cell{9n,types(layout,p,q,locals),W.Cell{115n,W.Long{params},W.Unknown{}}}}}}

# cg_save, called with the record of its caller.
def handed(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat,
           +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat) -> W.Locals:
  W.SetAt{1n,W.Long{ty},W.SetAt{0n,W.Record{r,0n,fields(H.row(),width(),events,on,code,locals,params,d,h,b,k,p,q)},W.BaseLocals{}}}

def body_run(+fuel: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat,
             +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {W.emit_with(saver(),handed(events,on,code,locals,params,ty,r,d,h,b,k,p,q),m,11n,fuel) ==
   D.machine(events,on,code,locals,ty,A.slot(params,locals),33n,Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},fuel,k,m) : S.Value}:
  {==}

def source_of(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +ty: Nat, +slot: Nat, short: {S.bits64(ty) == ty : Nat}) ->
  {D.source(events,on,code,locals,ty,slot,33n) == S.Good{P.saved(on,events,code,locals,ty,slot)} : S.Value}:
  +want : S.Value = S.Good{P.saved(on,events,code,locals,ty,slot)}
  %short : {D.source(events,on,code,locals,ty,slot,33n) == S.Good{P.saved(on,events,code,locals,_,slot)} : S.Value}
  P.numbered(events,on,code,locals,S.bits64(ty),slot)

def saves(+fn: W.Code, +ls: W.Locals, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +ty: Nat, +slot: Nat, +k: Nat, +m: Nat,
          actual: {W.emit_with(fn,ls,m,11n,10n) ==
            D.machine(events,on,code,locals,ty,slot,33n,Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}},10n,k,m) : S.Value},
          short: {S.bits64(ty) == ty : Nat}) ->
  {W.emit(fn,ls,m,11n) == S.Good{P.saved(on,events,code,locals,ty,slot)} : S.Value}:
  +writer : Y.Writer = Y.Procedure{Call.code(),Call.space(),W.BaseLocals{}}
  +want : S.Value = S.Good{P.saved(on,events,code,locals,ty,slot)}
  Equal.trans(S.Value,W.emit_with(fn,ls,m,11n,10n),D.machine(events,on,code,locals,ty,slot,33n,writer,10n,k,m),want,actual,
    Equal.trans(S.Value,D.machine(events,on,code,locals,ty,slot,33n,writer,10n,k,m),D.source(events,on,code,locals,ty,slot,33n),want,
      D.completed(events,on,code,locals,ty,slot,33n,writer,k,m,F.all(E.fields(33n,slot),k,m)),source_of(events,on,code,locals,ty,slot,short)))
