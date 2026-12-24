import Base
import ./Allocation.bend as A
import ./Bits.bend as B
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
import ./LebMachine.bend as LM
import ./PROOF.bend as P
import ./ProcedureCalls.bend as R
import ./RowPush.bend as T
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def saver() -> W.Code:
  Target.callee1891()

# cg_save calls the writer from its own frame.
def more() -> Nat:
  Nat.sub(LM.allowance(saver()),9n)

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
  W.SetAt{1n,W.Long{ty},W.SetAt{0n,W.Record{r,0n,fields(W.Reserved{H.row()},width(),events,on,code,locals,params,d,h,b,k,p,q)},W.BaseLocals{}}}

# Both number types are small, so the cut to 64 bits is done later.
def body_run(+fuel: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat,
             +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {W.emit_with(saver(),handed(events,on,code,locals,params,S.bits64(ty),r,d,h,b,k,p,q),m,11n,fuel) ==
   D.machine(events,on,code,locals,ty,A.slot(params,locals),33n,Y.Procedure{Call.code(),9n+more(),W.BaseLocals{}},fuel,k,m) : S.Value}:
  {==}

def source_of(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +ty: Nat, +slot: Nat, short: {S.bits64(ty) == ty : Nat}) ->
  {D.source(events,on,code,locals,ty,slot,33n) == S.Good{P.saved(on,events,code,locals,ty,slot)} : S.Value}:
  +want : S.Value = S.Good{P.saved(on,events,code,locals,ty,slot)}
  %short : {D.source(events,on,code,locals,ty,slot,33n) == S.Good{P.saved(on,events,code,locals,_,slot)} : S.Value}
  P.numbered(events,on,code,locals,S.bits64(ty),slot)

# The callee and its writer are inputs, so the statement runs neither.
def saves(+fn: W.Code, +writer: Y.Writer, +ls: W.Locals, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +ty: Nat, +slot: Nat, +k: Nat, +m: Nat,
          actual: {W.emit_with(fn,ls,m,11n,10n) == D.machine(events,on,code,locals,ty,slot,33n,writer,10n,k,m) : S.Value},
          calls: Y.Calls(E.fields(33n,slot),writer,k,m), short: {S.bits64(ty) == ty : Nat}) ->
  {W.emit(fn,ls,m,11n) == S.Good{P.saved(on,events,code,locals,ty,slot)} : S.Value}:
  +want : S.Value = S.Good{P.saved(on,events,code,locals,ty,slot)}
  Equal.trans(S.Value,W.emit_with(fn,ls,m,11n,10n),D.machine(events,on,code,locals,ty,slot,33n,writer,10n,k,m),want,actual,
    Equal.trans(S.Value,D.machine(events,on,code,locals,ty,slot,33n,writer,10n,k,m),D.source(events,on,code,locals,ty,slot,33n),want,
      D.completed(events,on,code,locals,ty,slot,33n,writer,k,m,calls),source_of(events,on,code,locals,ty,slot,short)))

def writes(+slot: Nat, +k: Nat, +m: Nat) -> Y.Calls(E.fields(33n,slot),Y.Procedure{Call.code(),9n+more(),W.BaseLocals{}},k,m):
  F.all_at(more(),W.BaseLocals{},E.fields(33n,slot),k,m)

# The table after the first event, written cell by cell.
def rows(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,on,S.extend_cells(events,[S.Scalar{B.low(32n,S.count(code))},S.Scalar{11n},S.Scalar{35n}]),events)

def global(code: List<&2,Nat>) -> List<&2,Nat>:
  S.concat(code,[35n,11n])

def spare() -> W.Slot:
  W.Reserved{W.Batch{2n,H.row()}}

def locals_of(+cells: W.Slot, wide: Bool, r0: Nat, regions: Bool, omitted: Bool, r: Nat) -> W.Locals:
  W.SetAt{1n,W.Record{r,0n,cells},W.SetAt{0n,W.Record{r0,0n,W.ReadOnly{W.Cell{294n,W.Flag{regions},W.Cell{363n,W.Flag{omitted},W.Unknown{}}}}},W.FlagAt{78n,52n,1n,wide,W.BaseLocals{}}}}

def keys() -> List<&2,Nat>:
  [0n,1n,2n,3n,25n]

def begin(+save: W.Code, +cells: W.Slot, +ls: W.Locals) -> R.At:
  R.At{W.Walk{W.Resting{W.EmptyStack{},ls,0n,22n},program(save),Target.plan(),Nil{}},cells}

# The whole run once its stack is known to suffice. Both programs are
# opaque here, so putting the parts together never opens them.
def started(+body: W.Code, +plan: W.Plan, +ls: W.Locals, +r: Nat, +cells: W.Slot, +m: Nat) -> S.Value:
  W.procedure_run(0n,Nat.add(W.code_size(body),W.plan_size(plan)),W.Walk{W.Resting{W.EmptyStack{},ls,0n,22n},body,plan,Nil{}},r,cells,keys(),m,144n)

def called(fits: Bool, result: S.Value, +save: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool,
           +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat) -> S.Value:
  +cells = fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q)
  R.lent_saved(fits,result,R.walked(Nat.add(W.code_size(program(save)),W.plan_size(Target.plan())),begin(save,cells,locals_of(cells,wide,r0,True{},False{},r)),r,m,144n),r,keys(),m,144n)

def reached(+save: W.Code, +events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool,
            +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {started(program(save),Target.plan(),locals_of(fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q),wide,r0,True{},False{},r),r,
     fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q),m) ==
   called(Nat.is_le(W.stack_need(save),128n),W.emit(save,handed(rows(on,events,code),on,global(code),locals,params,L.kind(wide),r,d,h,b,k,p,q),m,11n),
     save,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m) : S.Value}:
  match on wide:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def left(+save: W.Code, +events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool, +slot: Nat,
         +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {called(True{},S.Good{P.saved(on,rows(on,events,code),global(code),locals,L.kind(wide),slot)},save,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m) ==
   P.stored(S.Good{P.saved(on,rows(on,events,code),global(code),locals,L.kind(wide),slot)},P.state(rows(on,events,code),on,global(code),locals,params)) : S.Value}:
  match on wide:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def after_event(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>) ->
  {rows(on,events,code) == L.logged(on,events,code,35n,11n) : List<&2,List<&2,Nat>>}:
  match on:
    case True{}: T.materialized(events,[S.Scalar{B.low(32n,S.count(code))},S.Scalar{11n},S.Scalar{35n}])
    case False{}: {==}

def small(wide: Bool) -> {S.bits64(L.kind(wide)) == L.kind(wide) : Nat}:
  match wide:
    case True{}: {==}
    case False{}: {==}

# The callee is an input here, so the statement never runs it.
def moved(+fn: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat,
          +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat, +out: S.Value, short: {S.bits64(ty) == ty : Nat},
          actual: {W.emit_with(fn,handed(events,on,code,locals,params,S.bits64(ty),r,d,h,b,k,p,q),m,11n,10n) == out : S.Value}) ->
  {W.emit_with(fn,handed(events,on,code,locals,params,ty,r,d,h,b,k,p,q),m,11n,10n) == out : S.Value}:
  %short : {W.emit_with(fn,handed(events,on,code,locals,params,_,r,d,h,b,k,p,q),m,11n,10n) == out : S.Value}
  actual

def ran(+save: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool, +slot: Nat,
        +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat,
        fits: {Nat.is_le(W.stack_need(save),128n) == True{} : Bool},
        done: {W.emit(save,handed(rows(on,events,code),on,global(code),locals,params,L.kind(wide),r,d,h,b,k,p,q),m,11n) ==
               S.Good{P.saved(on,rows(on,events,code),global(code),locals,L.kind(wide),slot)} : S.Value}) ->
  {called(Nat.is_le(W.stack_need(save),128n),W.emit(save,handed(rows(on,events,code),on,global(code),locals,params,L.kind(wide),r,d,h,b,k,p,q),m,11n),
     save,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m) ==
   S.Good{S.Pair{S.Word{slot},L.record(L.logged(on,L.logged(on,events,code,35n,11n),global(code),33n,slot),on,S.concat(global(code),N.instruction(33n,slot)),
     S.extend_rows(locals,[L.kind(wide)]),params)}} : S.Value}:
  +ty = L.kind(wide)
  +out = global(code)
  +table = rows(on,events,code)
  +result : S.Value = S.Good{P.saved(on,table,out,locals,ty,slot)}
  +want : S.Value = S.Good{S.Pair{S.Word{slot},L.record(L.logged(on,L.logged(on,events,code,35n,11n),out,33n,slot),on,S.concat(out,N.instruction(33n,slot)),
    S.extend_rows(locals,[ty]),params)}}
  %Equal.sym(Bool,Nat.is_le(W.stack_need(save),128n),True{},fits) :
    {called(_,W.emit(save,handed(table,on,out,locals,params,ty,r,d,h,b,k,p,q),m,11n),save,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m) == want : S.Value}
  %Equal.sym(S.Value,W.emit(save,handed(table,on,out,locals,params,ty,r,d,h,b,k,p,q),m,11n),result,done) :
    {called(True{},_,save,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m) == want : S.Value}
  %Equal.sym(S.Value,called(True{},result,save,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m),P.stored(result,P.state(table,on,out,locals,params)),
      left(save,events,on,code,locals,params,wide,slot,r0,r,d,h,b,k,p,q,m)) : {_ == want : S.Value}
  %after_event(on,events,code) :
    {P.stored(result,P.state(table,on,out,locals,params)) ==
     S.Good{S.Pair{S.Word{slot},L.record(L.logged(on,_,out,33n,slot),on,S.concat(out,N.instruction(33n,slot)),S.extend_rows(locals,[ty]),params)}} : S.Value}
  P.tidy(on,table,out,locals,params,ty,slot)

def saved_with(+fn: W.Code, +writer: Y.Writer, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat, +slot: Nat,
               +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat,
               actual: {W.emit_with(fn,handed(events,on,code,locals,params,S.bits64(ty),r,d,h,b,k,p,q),m,11n,10n) ==
                        D.machine(events,on,code,locals,ty,slot,33n,writer,10n,k,m) : S.Value},
               calls: Y.Calls(E.fields(33n,slot),writer,k,m), +short: {S.bits64(ty) == ty : Nat}) ->
  {W.emit(fn,handed(events,on,code,locals,params,ty,r,d,h,b,k,p,q),m,11n) == S.Good{P.saved(on,events,code,locals,ty,slot)} : S.Value}:
  saves(fn,writer,handed(events,on,code,locals,params,ty,r,d,h,b,k,p,q),events,on,code,locals,ty,slot,k,m,
    moved(fn,events,on,code,locals,params,ty,r,d,h,b,k,p,q,m,D.machine(events,on,code,locals,ty,slot,33n,writer,10n,k,m),short,actual),calls,short)

def saved_in(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat, +short: {S.bits64(ty) == ty : Nat},
             +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {W.emit(saver(),handed(events,on,code,locals,params,ty,r,d,h,b,k,p,q),m,11n) ==
   S.Good{P.saved(on,events,code,locals,ty,A.slot(params,locals))} : S.Value}:
  saved_with(saver(),Y.Procedure{Call.code(),9n+more(),W.BaseLocals{}},events,on,code,locals,params,ty,A.slot(params,locals),r,d,h,b,k,p,q,m,
    body_run(10n,events,on,code,locals,params,ty,r,d,h,b,k,p,q,m),writes(A.slot(params,locals),k,m),short)

def nested() -> {Nat.is_le(W.stack_need(saver()),128n) == True{} : Bool}:
  {==}

def marks_in(+save: W.Code, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool,
          +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat,
             fits: {Nat.is_le(W.stack_need(save),128n) == True{} : Bool},
             done: {W.emit(save,handed(rows(on,events,code),on,global(code),locals,params,L.kind(wide),r,d,h,b,k,p,q),m,11n) ==
                    S.Good{P.saved(on,rows(on,events,code),global(code),locals,L.kind(wide),A.slot(params,locals))} : S.Value}) ->
  {started(program(save),Target.plan(),locals_of(fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q),wide,r0,True{},False{},r),r,
     fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q),m) == S.Good{L.marked(on,events,code,locals,params,wide)} : S.Value}:
  +cells = fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q)
  Equal.trans(S.Value,started(program(save),Target.plan(),locals_of(cells,wide,r0,True{},False{},r),r,cells,m),
    called(Nat.is_le(W.stack_need(save),128n),W.emit(save,handed(rows(on,events,code),on,global(code),locals,params,L.kind(wide),r,d,h,b,k,p,q),m,11n),
      save,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m),
    S.Good{L.marked(on,events,code,locals,params,wide)},reached(save,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m),
    ran(save,events,on,code,locals,params,wide,A.slot(params,locals),r0,r,d,h,b,k,p,q,m,fits,done))

def marks(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool,
          +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat) ->
  {started(program(saver()),Target.plan(),locals_of(fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q),wide,r0,True{},False{},r),r,
     fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q),m) == S.Good{L.marked(on,events,code,locals,params,wide)} : S.Value}:
  marks_in(saver(),events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m,nested(),
    saved_in(rows(on,events,code),on,global(code),locals,params,L.kind(wide),small(wide),r,d,h,b,k,p,q,m))

# Without regions, or with publications left out, the body returns -1.
def returned(+save: W.Code, regions: Bool, omitted: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool,
             +r0: Nat, +r: Nat, +d: Nat, +h: Nat, +b: Nat, +k: Nat, +p: Nat, +q: Nat, +m: Nat,
             run: {started(program(save),Target.plan(),locals_of(fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q),wide,r0,True{},False{},r),r,
               fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q),m) == S.Good{L.marked(on,events,code,locals,params,wide)} : S.Value}) ->
  {started(program(save),Target.plan(),locals_of(fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q),wide,r0,regions,omitted,r),r,
     fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q),m) ==
   S.Good{L.result(Bool.and(regions,Bool.not(omitted)),on,events,code,locals,params,wide)} : S.Value}:
  match regions omitted:
    case True{} False{}: run
    case True{} True{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def meant(+regions: Bool, +omitted: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool, +m: Nat) ->
  {G.eval(C.tree(),C.inputs(regions,omitted,events,on,code,locals,params,wide),S.Modulo{m}) ==
   S.Good{L.result(Bool.and(regions,Bool.not(omitted)),on,events,code,locals,params,wide)} : S.Value}:
  P.either(False{},S.Modulo{m},regions,omitted,events,on,code,locals,params,wide,P.whole(False{},S.Modulo{m},events,on,code,locals,params,wide,
    P.recorded_wrapped(m,events,on,code,locals,params,wide),
    P.reserved_wrapped(m,L.logged(on,events,code,35n,11n),on,S.concat(code,[35n,11n]),locals,params,wide,
      P.state(L.logged(on,events,code,35n,11n),on,code,locals,params),P.state(events,on,code,locals,params))))

def enough() -> {Nat.is_le(W.stack_need(Target.code()),144n) == True{} : Bool}:
  {==}

def looked(+a: W.Locals, +b: W.Locals, same: {a == b : W.Locals}) -> {W.get(a,1n) == W.get(b,1n) : W.Slot}:
  %same : {W.get(a,1n) == W.get(_,1n) : W.Slot}
  {==}

# Move the result to the emitted function, input by input. Comparing the
# two whole runs would execute both of them.
def placed(+body: W.Code, +whole: W.Code, +plan: W.Plan, +ls: W.Locals, +cells: W.Slot, +value: W.Slot, +rest: W.Slot, +wide: Bool, +r0: Nat, +regions: Bool, +omitted: Bool, +r: Nat, +m: Nat, +out: S.Value, +ks: List<&2,Nat>,
           order: {keys() == ks : List<&2,Nat>}, same: {body == whole : W.Code}, shape: {cells == W.Cell{0n,value,rest} : W.Slot}, +input: {locals_of(W.Cell{0n,value,rest},wide,r0,regions,omitted,r) == ls : W.Locals},
           fits: {Nat.is_le(W.stack_need(whole),144n) == True{} : Bool},
           run: {started(body,plan,locals_of(cells,wide,r0,regions,omitted,r),r,cells,m) == out : S.Value}) ->
  {W.run_beside(1n,0n,whole,ls,m,plan,ks,22n,144n) == out : S.Value}:
  %order : {W.run_beside(1n,0n,whole,ls,m,plan,_,22n,144n) == out : S.Value}
  +given : W.Slot = W.Cell{0n,value,rest}
  %looked(locals_of(given,wide,r0,regions,omitted,r),ls,input) : {W.procedure_open(0n,whole,ls,_,m,plan,keys(),22n,144n) == out : S.Value}
  %Equal.sym(Bool,Nat.is_le(W.stack_need(whole),144n),True{},fits) : {S.within(_,started(whole,plan,ls,r,given,m)) == out : S.Value}
  %same : {started(_,plan,ls,r,given,m) == out : S.Value}
  %input : {started(body,plan,_,r,given,m) == out : S.Value}
  %shape : {started(body,plan,locals_of(_,wide,r0,regions,omitted,r),r,_,m) == out : S.Value}
  run

def others(on: Bool, +code: List<&2,Nat>, locals: List<&2,List<&2,Nat>>, params: Nat, b: Nat, k: Nat, p: Nat, q: Nat) -> W.Slot:
  W.Cell{4n,W.Flag{on},W.Cell{5n,W.Header{k,W.Packed{b,S.count(code),code}},W.Cell{9n,types(width(),p,q,locals),W.Cell{115n,W.Long{params},W.Unknown{}}}}}

def Target.execution(regions,omitted,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m):
  +regions = regions
  +omitted = omitted
  +events = events
  +on = on
  +code = code
  +locals = locals
  +params = params
  +wide = wide
  +r0 = r0
  +r = r
  +d = d
  +h = h
  +b = b
  +k = k
  +p = p
  +q = q
  +m = m
  +want : S.Value = S.Good{L.result(Bool.and(regions,Bool.not(omitted)),on,events,code,locals,params,wide)}
  Equal.trans(S.Value,W.run_beside(1n,0n,Target.code(),Target.inputs(regions,omitted,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q),m,Target.plan(),[0n,1n,2n,3n,25n],22n,144n),
    want,G.eval(C.tree(),C.inputs(regions,omitted,events,on,code,locals,params,wide),S.Modulo{m}),
    placed(program(saver()),Target.code(),Target.plan(),Target.inputs(regions,omitted,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q),
      fields(spare(),width(),events,on,code,locals,params,d,h,b,k,p,q),table(spare(),d,h,events),others(on,code,locals,params,b,k,p,q),wide,r0,regions,omitted,r,m,want,[0n,1n,2n,3n,25n],{==},{==},{==},{==},enough(),
      returned(saver(),regions,omitted,events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m,marks(events,on,code,locals,params,wide,r0,r,d,h,b,k,p,q,m))),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(regions,omitted,events,on,code,locals,params,wide),S.Modulo{m}),want,meant(regions,omitted,events,on,code,locals,params,wide,m)))
