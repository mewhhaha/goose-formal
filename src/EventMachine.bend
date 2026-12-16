import Base
import ./Bits.bend as B
import ./EventInstruction.bend as I
import ./Fields.bend as Y
import ./Immediate.bend as U
import ./ImmediateMachine.bend as M
import ./LebMachine.bend as H
import ./Parts.bend as P
import ./Semantics.bend as S
import ./Wasm.bend as W

def fields(tag: Nat, slot: Nat) -> List<&2,Y.Field>:
  [Y.Byte{tag},Y.Unsigned{slot}]

def slow(writer: Y.Writer, fuel: Nat, xs: List<&2,Nat>, tag: Nat, slot: Nat, ptr: Nat, m: Nat) -> S.Value:
  +fs = fields(tag,slot)
  Y.run(fs,writer,ptr,xs,Nil{},0n,0n,Y.capacity(fs),m,fuel)

def paths(+xs: List<&2,Nat>, +tag: Nat, +slot: Nat, last: S.Value) -> S.Value:
  first = P.buffer(xs,[tag,H.low(slot)])
  second = P.buffer(xs,[tag,H.leading(slot),H.low(S.signed_shift(slot,7n))])
  H.select(slot,first,second,last)

def logged(events: List<&2,List<&2,Nat>>, code: List<&2,Nat>, tag: Nat, slot: Nat) -> S.Value:
  row : List<&2,S.Cell> = [S.Scalar{B.low(32n,S.count(code))},S.Scalar{B.low(32n,slot)},S.Scalar{tag}]
  S.table(S.extend_cells(events,row))

def machine(+events: List<&2,List<&2,Nat>>, enable: Bool, active: Bool, row: S.Value, +out: S.Value) -> S.Value:
  +skip = S.apply(~S.pair,S.table(events),out)
  on = S.choose(S.bit(Bool.not(enable)),skip,S.apply(~S.pair,row,out))
  S.choose(S.bit(Bool.not(active)),skip,on)

# The compiler uses br_if to skip the entire event before the writer.
# The two guards affect only the table observation.
def branch(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +active: Bool, +row: S.Value, +out: S.Value) ->
  {machine(events,enabled,active,row,out) == S.apply(~S.pair,I.when(events,active,enabled,row),out) : S.Value}:
  match enabled active:
    case True{} True{}: {==}
    case False{} True{}: {==}
    case _ False{}: {==}

def written(+writer: Y.Writer, +code: List<&2,Nat>, +tag: Nat, +slot: Nat, +ptr: Nat, +m: Nat,
            calls: Y.Calls(fields(tag,slot),writer,ptr,m)) ->
  {paths(code,B.low(8n,tag),slot,slow(writer,10n,code,tag,slot,ptr,m)) ==
   P.buffer(code,B.low(8n,tag) <> P.unsigned(slot)) : S.Value}:
  checked = M.slow(fields(tag,slot),writer,ptr,code,m,calls)
  M.opcode(code,B.low(8n,tag),slot,slow(writer,10n,code,tag,slot,ptr,m),checked)

def agree(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +active: Bool, +row: S.Value,
          +out: S.Value, +goose: S.Value, +want: S.Value,
          one: {out == want : S.Value}, two: {goose == want : S.Value}) ->
  {machine(events,enabled,active,row,out) == S.apply(~S.pair,I.when(events,active,enabled,row),goose) : S.Value}:
  same = Equal.trans(S.Value,out,want,goose,one,Equal.sym(S.Value,goose,want,two))
  %same : {machine(events,enabled,active,row,out) == S.apply(~S.pair,I.when(events,active,enabled,row),_) : S.Value}
  branch(events,enabled,active,row,out)

def paths_in(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>, +params: Nat,
             +slot: Nat, +tag: Nat, writer: Y.Writer, fuel: Nat, ptr: Nat, m: Nat) -> S.Value:
  row = logged(events,code,B.low(8n,tag),slot)
  result = paths(code,B.low(8n,tag),slot,slow(writer,fuel,code,tag,slot,ptr,m))
  machine(events,enabled,I.access(params,slot),row,result)

def source(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +tag: Nat) -> S.Value:
  row = logged(events,code,B.low(8n,tag),slot)
  S.apply(~S.pair,I.when(events,I.access(params,slot),enabled,row),U.op(code,S.word(B.low(8n,tag)),slot))

def completed(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>, +params: Nat,
            +slot: Nat, +tag: Nat, +writer: Y.Writer, +ptr: Nat, +m: Nat, calls: Y.Calls(fields(tag,slot),writer,ptr,m)) ->
  {paths_in(events,enabled,code,params,slot,tag,writer,10n,ptr,m) ==
   source(events,enabled,code,params,slot,tag) : S.Value}:
  +row = logged(events,code,B.low(8n,tag),slot)
  +out = paths(code,B.low(8n,tag),slot,slow(writer,10n,code,tag,slot,ptr,m))
  +active = I.access(params,slot)
  +want = P.buffer(code,B.low(8n,tag) <> P.unsigned(slot))
  agree(events,enabled,active,row,out,U.op(code,S.word(B.low(8n,tag)),slot),want,
    written(writer,code,tag,slot,ptr,m,calls),U.opcode(code,B.low(8n,tag),slot))

def link(+body: W.Code, +ls: W.Locals, +m: Nat, +paths: S.Value, +src: S.Value, +goal: S.Value,
         actual: {W.emit_with(body,ls,m,11n,10n) == paths : S.Value},
         proof: {paths == goal : S.Value}, returns: {src == goal : S.Value}) ->
  {W.emit(body,ls,m,11n) == src : S.Value}:
  Equal.trans(S.Value,W.emit_with(body,ls,m,11n,10n),paths,src,actual,
    Equal.trans(S.Value,paths,goal,src,proof,Equal.sym(S.Value,src,goal,returns)))
