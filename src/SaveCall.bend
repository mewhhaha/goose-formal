import Base
import ./Bits.bend as B
import ./Emission.bend as N
import ./EmissionMachine.bend as H
import ./EventMachine.bend as E
import ./EventReturn.bend as D
import ./FieldCalls.bend as F
import ./Fields.bend as Y
import ./LebCall.bend as Call
import ./Parts.bend as P
import ./Semantics.bend as S
import ./Wasm.bend as W

# cg_save, called by itself: it appends a row to the table of locals, an
# event and an instruction, and returns the number of the new local. See
# AccessCall.bend.
def input(events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, locals: List<&2,List<&2,Nat>>, params: Nat, ty: Nat,
          r: Nat, d: Nat, h: Nat, b: Nat, k: Nat, p: Nat, q: Nat) -> W.Locals:
  W.SetAt{1n,W.Long{ty},W.SetAt{0n,W.Record{r,0n,
    W.Cell{0n,W.Header{h,W.Rows{d,9n,W.Reserved{H.row()},events}},W.Cell{4n,W.Flag{on},
      W.Cell{5n,W.Header{k,W.Packed{b,S.count(code),code}},
        W.Cell{9n,W.Header{q,W.Rows{p,8n,W.Reserved{W.Column{0n,0n,W.Word{},W.Unknown{}}},locals}},
          W.Cell{115n,W.Long{params},W.Unknown{}}}}}}},W.BaseLocals{}}}

def number(params: Nat, locals: List<&2,List<&2,Nat>>) -> Nat:
  S.sum(64n,params,S.rows(locals))

def rows(+events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, +tag: Nat, +slot: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,on,
    S.extend_cells(events,[S.Scalar{B.low(32n,S.count(code))},S.Scalar{B.low(32n,slot)},S.Scalar{B.low(8n,tag)}]),events)

# The type of the local is stored as it was passed.
def added(+locals: List<&2,List<&2,Nat>>, +ty: Nat, +slot: Nat) -> S.Atom:
  S.Pair{S.Word{slot},S.Table{S.extend_cells(locals,[S.Scalar{ty}])}}

def result(+local: S.Atom, +events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, +tag: Nat, +slot: Nat) -> S.Value:
  S.Good{S.Pair{local,S.Pair{S.Table{rows(events,on,code,tag,slot)},S.Buffer{code,N.instruction(tag,slot)}}}}

def saved(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat, +tag: Nat) -> S.Value:
  result(added(locals,ty,number(params,locals)),events,on,code,tag,number(params,locals))

# The machine of EventReturn.bend with any pair for the new local.
def machine(+local: S.Atom, +events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, +tag: Nat, +slot: Nat,
            writer: Y.Writer, fuel: Nat, ptr: Nat, m: Nat) -> S.Value:
  +value : S.Value = S.Good{local}
  logged = E.logged(events,code,B.low(8n,tag),slot)
  +written = Y.call(writer,ptr,Nil{},slot,m,fuel)
  S.choose(S.bit(Bool.not(on)),D.paths(value,S.table(events),code,tag,slot,written),
    D.paths(value,logged,code,tag,slot,written))

def branch(+on: Bool, +local: S.Atom, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +tag: Nat, +slot: Nat,
           +writer: Y.Writer, +ptr: Nat, +m: Nat,
           same: {E.paths(code,B.low(8n,tag),slot,E.slow(writer,10n,code,tag,slot,ptr,m)) == P.buffer(code,B.low(8n,tag) <> P.unsigned(slot)) : S.Value}) ->
  {machine(local,events,on,code,tag,slot,writer,10n,ptr,m) == result(local,events,on,code,tag,slot) : S.Value}:
  match on:
    case False{}:
      D.done(local,S.Table{events},code,tag,slot,writer,ptr,m,P.buffer(code,B.low(8n,tag) <> P.unsigned(slot)),same)
    case True{}:
      row : List<&2,S.Cell> = [S.Scalar{B.low(32n,S.count(code))},S.Scalar{B.low(32n,slot)},S.Scalar{B.low(8n,tag)}]
      D.done(local,S.Table{S.extend_cells(events,row)},code,tag,slot,writer,ptr,m,P.buffer(code,B.low(8n,tag) <> P.unsigned(slot)),same)

def linked(+fn: W.Code, +ls: W.Locals, +m: Nat, +paths: S.Value, +to: S.Value,
           actual: {W.emit_with(fn,ls,m,11n,10n) == paths : S.Value}, proof: {paths == to : S.Value}) ->
  {W.emit(fn,ls,m,11n) == to : S.Value}:
  Equal.trans(S.Value,W.emit_with(fn,ls,m,11n,10n),paths,to,actual,proof)

# The writer stays opaque while the paths are put together.
def followed(+fn: W.Code, +w: Y.Writer, +tag: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat,
             +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat,
             actual: {W.emit_with(fn,input(events,on,code,locals,params,ty,r,d,h,b,k,p,q),m,11n,10n) ==
                      machine(added(locals,ty,number(params,locals)),events,on,code,tag,number(params,locals),w,10n,k,m) : S.Value},
             calls: Y.Calls(E.fields(tag,number(params,locals)),w,k,m)) ->
  {W.emit(fn,input(events,on,code,locals,params,ty,r,d,h,b,k,p,q),m,11n) == saved(events,on,code,locals,params,ty,tag) : S.Value}:
  linked(fn,input(events,on,code,locals,params,ty,r,d,h,b,k,p,q),m,
    machine(added(locals,ty,number(params,locals)),events,on,code,tag,number(params,locals),w,10n,k,m),
    saved(events,on,code,locals,params,ty,tag),actual,
    branch(on,added(locals,ty,number(params,locals)),events,code,tag,number(params,locals),w,k,m,
      E.written(w,code,tag,number(params,locals),k,m,calls)))

def called(+extra: Nat, +fn: W.Code, +tag: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat,
           +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat,
           actual: {W.emit_with(fn,input(events,on,code,locals,params,ty,r,d,h,b,k,p,q),m,11n,10n) ==
                    machine(added(locals,ty,number(params,locals)),events,on,code,tag,number(params,locals),Y.Procedure{Call.code(),9n+extra,W.BaseLocals{}},10n,k,m) : S.Value}) ->
  {W.emit(fn,input(events,on,code,locals,params,ty,r,d,h,b,k,p,q),m,11n) == saved(events,on,code,locals,params,ty,tag) : S.Value}:
  followed(fn,Y.Procedure{Call.code(),9n+extra,W.BaseLocals{}},tag,events,on,code,locals,params,ty,r,d,h,b,k,p,q,m,actual,
    F.all_at(extra,W.BaseLocals{},E.fields(tag,number(params,locals)),k,m))
