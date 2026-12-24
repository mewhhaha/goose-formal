import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def table(events: List<&2,List<&2,Nat>>, data0: Nat, header0: Nat) -> W.Slot:
  row : W.Slot = W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Column{8n,2n,W.Byte{},W.Unknown{}}}}
  W.Header{header0,W.Rows{data0,9n,W.Reserved{row},events}}

def others(on: Bool, +code: List<&2,Nat>, labels: List<&2,List<&2,Nat>>, data2: Nat, header2: Nat, data3: Nat, header3: Nat) -> W.Slot:
  W.Cell{4n,W.Flag{on},W.Cell{5n,W.Header{header2,W.Packed{data2,S.count(code),code}},
    W.Cell{21n,W.Header{header3,W.Rows{data3,8n,W.Column{0n,0n,W.Word{},W.Unknown{}},labels}},W.Unknown{}}}}

# The run after its stack is known to suffice. The body stays opaque
# here, so putting the two together never opens it.
def started(+body: W.Code, +plan: W.Plan, +ls: W.Locals, +record: Nat, +cells: W.Slot, m: Nat) -> S.Value:
  W.procedure_run(0n,Nat.add(W.code_size(body),W.plan_size(plan)),
    W.Walk{W.Resting{W.EmptyStack{},ls,0n,1n},body,plan,Nil{}},record,cells,[0n,1n,2n,6n],m,48n)

def receiver(record: Nat, value: W.Slot, rest: W.Slot) -> W.Locals:
  W.SetAt{0n,W.Record{record,0n,W.Cell{0n,value,rest}},W.BaseLocals{}}

def enough() -> {Nat.is_le(W.stack_need(Target.code()),48n) == True{} : Bool}:
  {==}

def looked(+a: W.Locals, +b: W.Locals, same: {a == b : W.Locals}) -> {W.get(a,0n) == W.get(b,0n) : W.Slot}:
  %same : {W.get(a,0n) == W.get(_,0n) : W.Slot}
  {==}

def opened(+body: W.Code, +plan: W.Plan, +ls: W.Locals, +record: Nat, +value: W.Slot, +rest: W.Slot, +m: Nat, +to: S.Value,
           input: {ls == receiver(record,value,rest) : W.Locals},
           fits: {Nat.is_le(W.stack_need(body),48n) == True{} : Bool},
           run: {started(body,plan,ls,record,W.Cell{0n,value,rest},m) == to : S.Value}) ->
  {W.run_procedure(0n,body,ls,m,plan,[0n,1n,2n,6n],1n,48n) == to : S.Value}:
  %Equal.sym(W.Slot,W.get(ls,0n),W.get(receiver(record,value,rest),0n),looked(ls,receiver(record,value,rest),input)) :
    {W.procedure_open(0n,body,ls,_,m,plan,[0n,1n,2n,6n],1n,48n) == to : S.Value}
  %Equal.sym(Bool,Nat.is_le(W.stack_need(body),48n),True{},fits) :
    {S.within(_,started(body,plan,ls,record,W.Cell{0n,value,rest},m)) == to : S.Value}
  run

# The whole body runs along its plan, one part of the record at a time.
# Each case is a definition of its own, within the kernel's step limit.
def logged(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +h: List<&2,Nat>, +t: List<&2,List<&2,Nat>>, +record: Nat, +data0: Nat, +header0: Nat,
         +data2: Nat, +header2: Nat, +data3: Nat, +header3: Nat, +m: Nat) ->
  {started(Target.code(),Target.plan(),Target.inputs(events,True{},code,h <> t,record,data0,header0,data2,header2,data3,header3),record,W.Cell{0n,table(events,data0,header0),others(True{},code,h <> t,data2,header2,data3,header3)},m) ==
    G.eval(C.tree(),C.inputs(events,True{},code,h <> t),S.Modulo{m}) : S.Value}:
  {==}

def silent(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +h: List<&2,Nat>, +t: List<&2,List<&2,Nat>>, +record: Nat, +data0: Nat, +header0: Nat,
         +data2: Nat, +header2: Nat, +data3: Nat, +header3: Nat, +m: Nat) ->
  {started(Target.code(),Target.plan(),Target.inputs(events,False{},code,h <> t,record,data0,header0,data2,header2,data3,header3),record,W.Cell{0n,table(events,data0,header0),others(False{},code,h <> t,data2,header2,data3,header3)},m) ==
    G.eval(C.tree(),C.inputs(events,False{},code,h <> t),S.Modulo{m}) : S.Value}:
  {==}

def logged_empty(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +record: Nat, +data0: Nat, +header0: Nat,
         +data2: Nat, +header2: Nat, +data3: Nat, +header3: Nat, +m: Nat) ->
  {started(Target.code(),Target.plan(),Target.inputs(events,True{},code,Nil{},record,data0,header0,data2,header2,data3,header3),record,W.Cell{0n,table(events,data0,header0),others(True{},code,Nil{},data2,header2,data3,header3)},m) ==
    G.eval(C.tree(),C.inputs(events,True{},code,Nil{}),S.Modulo{m}) : S.Value}:
  {==}

def silent_empty(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +record: Nat, +data0: Nat, +header0: Nat,
         +data2: Nat, +header2: Nat, +data3: Nat, +header3: Nat, +m: Nat) ->
  {started(Target.code(),Target.plan(),Target.inputs(events,False{},code,Nil{},record,data0,header0,data2,header2,data3,header3),record,W.Cell{0n,table(events,data0,header0),others(False{},code,Nil{},data2,header2,data3,header3)},m) ==
    G.eval(C.tree(),C.inputs(events,False{},code,Nil{}),S.Modulo{m}) : S.Value}:
  {==}

def ran(on: Bool, labels: List<&2,List<&2,Nat>>, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +record: Nat, +data0: Nat, +header0: Nat,
        +data2: Nat, +header2: Nat, +data3: Nat, +header3: Nat, +m: Nat) ->
  {started(Target.code(),Target.plan(),Target.inputs(events,on,code,labels,record,data0,header0,data2,header2,data3,header3),record,
      W.Cell{0n,table(events,data0,header0),others(on,code,labels,data2,header2,data3,header3)},m) ==
    G.eval(C.tree(),C.inputs(events,on,code,labels),S.Modulo{m}) : S.Value}:
  match on labels:
    case True{} Nil{}: logged_empty(events,code,record,data0,header0,data2,header2,data3,header3,m)
    case False{} Nil{}: silent_empty(events,code,record,data0,header0,data2,header2,data3,header3,m)
    case True{} h <> t: logged(events,code,h,t,record,data0,header0,data2,header2,data3,header3,m)
    case False{} h <> t: silent(events,code,h,t,record,data0,header0,data2,header2,data3,header3,m)

def Target.execution(events,on,code,labels,record,data0,header0,data2,header2,data3,header3,m):
  +events = events
  +on = on
  +code = code
  +labels = labels
  +record = record
  +data0 = data0
  +header0 = header0
  +data2 = data2
  +header2 = header2
  +data3 = data3
  +header3 = header3
  +m = m
  opened(Target.code(),Target.plan(),Target.inputs(events,on,code,labels,record,data0,header0,data2,header2,data3,header3),record,
    table(events,data0,header0),others(on,code,labels,data2,header2,data3,header3),m,
    G.eval(C.tree(),C.inputs(events,on,code,labels),S.Modulo{m}),{==},enough(),
    ran(on,labels,events,code,record,data0,header0,data2,header2,data3,header3,m))
