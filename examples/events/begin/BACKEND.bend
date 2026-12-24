import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Mask.bend as M
import ./Octet.bend as Octet
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def table(events: List<&2,List<&2,Nat>>, data0: Nat, header0: Nat) -> W.Slot:
  row : W.Slot = W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Column{8n,2n,W.Byte{},W.Unknown{}}}}
  W.Header{header0,W.Rows{data0,9n,W.Reserved{row},events}}

def others(on: Bool, +code: List<&2,Nat>, labels: List<&2,List<&2,Nat>>, serial: Nat, data2: Nat, header2: Nat, data3: Nat, header3: Nat) -> W.Slot:
  W.Cell{4n,W.Flag{on},W.Cell{5n,W.Header{header2,W.Packed{data2,S.count(code),code}},
    W.Cell{21n,W.Header{header3,W.Rows{data3,8n,W.Reserved{W.Column{0n,0n,W.Word{},W.Unknown{}}},labels}},W.Cell{123n,W.Long{serial},W.Unknown{}}}}}

# The run after its stack is known to suffice. The body stays opaque
# here, so putting the two together never opens it.
def started(+body: W.Code, +plan: W.Plan, +ls: W.Locals, +record: Nat, +cells: W.Slot, m: Nat) -> S.Value:
  W.procedure_run(0n,Nat.add(W.code_size(body),W.plan_size(plan)),
    W.Walk{W.Resting{W.EmptyStack{},ls,0n,2n},body,plan,Nil{}},record,cells,[0n,1n,2n,6n,26n],m,48n)

def receiver(record: Nat, value: W.Slot, rest: W.Slot, op: Nat, result: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{result},W.SetAt{1n,W.Long{op},W.SetAt{0n,W.Record{record,0n,W.Cell{0n,value,rest}},W.BaseLocals{}}}}

def enough() -> {Nat.is_le(W.stack_need(Target.code()),48n) == True{} : Bool}:
  {==}

def looked(+a: W.Locals, +b: W.Locals, same: {a == b : W.Locals}) -> {W.get(a,0n) == W.get(b,0n) : W.Slot}:
  %same : {W.get(a,0n) == W.get(_,0n) : W.Slot}
  {==}

def opened(+body: W.Code, +plan: W.Plan, +ls: W.Locals, +record: Nat, +value: W.Slot, +rest: W.Slot, +op: Nat, +result: Nat, +m: Nat, +to: S.Value,
           input: {ls == receiver(record,value,rest,op,result) : W.Locals},
           fits: {Nat.is_le(W.stack_need(body),48n) == True{} : Bool},
           run: {started(body,plan,ls,record,W.Cell{0n,value,rest},m) == to : S.Value}) ->
  {W.run_procedure(0n,body,ls,m,plan,[0n,1n,2n,6n,26n],2n,48n) == to : S.Value}:
  %Equal.sym(W.Slot,W.get(ls,0n),W.get(receiver(record,value,rest,op,result),0n),looked(ls,receiver(record,value,rest,op,result),input)) :
    {W.procedure_open(0n,body,ls,_,m,plan,[0n,1n,2n,6n,26n],2n,48n) == to : S.Value}
  %Equal.sym(Bool,Nat.is_le(W.stack_need(body),48n),True{},fits) :
    {S.within(_,started(body,plan,ls,record,W.Cell{0n,value,rest},m)) == to : S.Value}
  run

# The code cuts an operand to 32 bits before it stores the low byte.
def cut(x: Nat) -> Nat:
  B.low(8n,B.low(32n,x))

# A written byte is also masked, as in the source.
def masked(x: Nat) -> Nat:
  B.low(8n,B.low(32n,B.masked(64n,x,255n)))

def kept(+x: Nat) -> {cut(x) == B.low(8n,x) : Nat}:
  M.lower(8n,24n,x)

# The event rows, with the opcode as it is stored.
def rows(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, op: Nat) -> S.Value:
  Bool.pick(S.Value,on,S.table(S.extend_cells(events,[S.Scalar{B.low(32n,S.count(code))},S.Scalar{0n},S.Scalar{op}])),S.table(events))

def left(+on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +op: Nat, +x: Nat, +y: Nat, +m: Nat) -> S.Value:
  P.finished(S.Modulo{m},rows(on,events,code,op),S.word(x),S.word(y),on,events,code,labels,serial)

# The whole body runs along its plan, one part of the record at a time.
# Both operands are opaque here, which keeps the terms small.
def run(+on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +a: Nat, +b: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data2: Nat, +header2: Nat, +data3: Nat, +header3: Nat, +m: Nat) -> S.Value:
  +value = table(events,data0,header0)
  +rest = others(on,code,labels,serial,data2,header2,data3,header3)
  started(Target.code(),Target.plan(),receiver(record,value,rest,a,b),record,W.Cell{0n,value,rest},m)

def logged(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +a: Nat, +b: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data2: Nat, +header2: Nat, +data3: Nat, +header3: Nat, +m: Nat) ->
  {run(True{},events,code,labels,serial,a,b,record,data0,header0,data2,header2,data3,header3,m) == left(True{},events,code,labels,serial,cut(a),masked(a),masked(b),m) : S.Value}:
  {==}

def silent(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +a: Nat, +b: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data2: Nat, +header2: Nat, +data3: Nat, +header3: Nat, +m: Nat) ->
  {run(False{},events,code,labels,serial,a,b,record,data0,header0,data2,header2,data3,header3,m) == left(False{},events,code,labels,serial,cut(a),masked(a),masked(b),m) : S.Value}:
  {==}

def ran(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +a: Nat, +b: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data2: Nat, +header2: Nat, +data3: Nat, +header3: Nat, +m: Nat) ->
  {run(on,events,code,labels,serial,a,b,record,data0,header0,data2,header2,data3,header3,m) == left(on,events,code,labels,serial,cut(a),masked(a),masked(b),m) : S.Value}:
  match on:
    case True{}: logged(events,code,labels,serial,a,b,record,data0,header0,data2,header2,data3,header3,m)
    case False{}: silent(events,code,labels,serial,a,b,record,data0,header0,data2,header2,data3,header3,m)

def source(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +op: Nat, +result: Nat, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(events,on,code,labels,serial,op,result),S.Modulo{m}) ==
    P.finished(S.Modulo{m},rows(on,events,code,B.low(8n,S.bits64(op))),P.narrowed(S.bits64(op)),P.narrowed(S.bits64(result)),on,events,code,labels,serial) : S.Value}:
  match on:
    case True{}: {==}
    case False{}: {==}

# The source masks both bytes and narrows them. The results agree.
def same(+on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {left(on,events,code,labels,serial,cut(a),masked(a),masked(b),m) ==
    P.finished(S.Modulo{m},rows(on,events,code,B.low(8n,a)),P.narrowed(a),P.narrowed(b),on,events,code,labels,serial) : S.Value}:
  +x = B.low(8n,a)
  +y = B.low(8n,b)
  +to = P.finished(S.Modulo{m},rows(on,events,code,x),P.narrowed(a),P.narrowed(b),on,events,code,labels,serial)
  %Equal.sym(Nat,cut(a),x,kept(a)) : {left(on,events,code,labels,serial,_,masked(a),masked(b),m) == to : S.Value}
  %Equal.sym(Nat,masked(a),x,Octet.same(a)) : {left(on,events,code,labels,serial,x,_,masked(b),m) == to : S.Value}
  %Equal.sym(Nat,masked(b),y,Octet.same(b)) : {left(on,events,code,labels,serial,x,x,_,m) == to : S.Value}
  %Equal.sym(S.Value,P.narrowed(a),S.word(x),P.low(a)) :
    {left(on,events,code,labels,serial,x,x,y,m) == P.finished(S.Modulo{m},rows(on,events,code,x),_,P.narrowed(b),on,events,code,labels,serial) : S.Value}
  %Equal.sym(S.Value,P.narrowed(b),S.word(y),P.low(b)) :
    {left(on,events,code,labels,serial,x,x,y,m) == P.finished(S.Modulo{m},rows(on,events,code,x),S.word(x),_,on,events,code,labels,serial) : S.Value}
  {==}

def joined(+on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +labels: List<&2,List<&2,Nat>>, +serial: Nat, +op: Nat, +result: Nat, +record: Nat, +data0: Nat, +header0: Nat, +data2: Nat, +header2: Nat, +data3: Nat, +header3: Nat, +m: Nat) ->
  {run(on,events,code,labels,serial,S.bits64(op),S.bits64(result),record,data0,header0,data2,header2,data3,header3,m) ==
    G.eval(C.tree(),C.inputs(events,on,code,labels,serial,op,result),S.Modulo{m}) : S.Value}:
  +a = S.bits64(op)
  +b = S.bits64(result)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(events,on,code,labels,serial,op,result),S.Modulo{m}),
      P.finished(S.Modulo{m},rows(on,events,code,B.low(8n,a)),P.narrowed(a),P.narrowed(b),on,events,code,labels,serial),source(on,events,code,labels,serial,op,result,m)) :
    {run(on,events,code,labels,serial,a,b,record,data0,header0,data2,header2,data3,header3,m) == _ : S.Value}
  Equal.trans(S.Value,run(on,events,code,labels,serial,a,b,record,data0,header0,data2,header2,data3,header3,m),
    left(on,events,code,labels,serial,cut(a),masked(a),masked(b),m),
    P.finished(S.Modulo{m},rows(on,events,code,B.low(8n,a)),P.narrowed(a),P.narrowed(b),on,events,code,labels,serial),
    ran(on,events,code,labels,serial,a,b,record,data0,header0,data2,header2,data3,header3,m),same(on,events,code,labels,serial,a,b,m))

def Target.execution(events,on,code,labels,serial,op,result,record,data0,header0,data2,header2,data3,header3,m):
  +events = events
  +on = on
  +code = code
  +labels = labels
  +serial = serial
  +op = op
  +result = result
  +record = record
  +data0 = data0
  +header0 = header0
  +data2 = data2
  +header2 = header2
  +data3 = data3
  +header3 = header3
  +m = m
  opened(Target.code(),Target.plan(),Target.inputs(events,on,code,labels,serial,op,result,record,data0,header0,data2,header2,data3,header3),record,
    table(events,data0,header0),others(on,code,labels,serial,data2,header2,data3,header3),S.bits64(op),S.bits64(result),m,
    G.eval(C.tree(),C.inputs(events,on,code,labels,serial,op,result),S.Modulo{m}),{==},enough(),
    joined(on,events,code,labels,serial,op,result,record,data0,header0,data2,header2,data3,header3,m))
