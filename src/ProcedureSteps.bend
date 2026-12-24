import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Wasm.bend as W

# A caller is proved one call at a time. Its run and its captured body
# stop before every call. The caller's own instructions then never look
# inside a callee, whose result enters as an equation.

# What stays the same during a run.
type Around is Data:
  Around{depth: Nat, record: Nat, keys: List<&2,Nat>, m: Nat, limit: Nat}

# The run waits in front of a call, has split on a test, or is over.
type Stop is Data:
  Waiting{fuel: Nat, plan: W.Plan, code: W.Code, rest: List<&2,W.Route>, stack: W.Stack, locals: W.Locals, top: Nat, room: Nat, fields: W.Slot}
  Forked{test: Bool, yes: Stop, no: Stop}
  Finished{result: S.Value}
  Astray{}

def lends(plan: W.Plan) -> Bool:
  match plan:
    case W.LendEvents{_,_,_}: True{}
    case W.LendSaved{_,_,_}: True{}
    case W.LendLocal{_,_}: True{}
    case W.LendBytes{_,_}: True{}
    case W.LendConstant{_,_}: True{}
    case W.LendChoice{_}: True{}
    case _: False{}

# The same steps as the runner, up to the next call.
def pause(fuel: Nat, walk: W.Walk, +fields: W.Slot, +f: Around) -> Stop:
  match fuel walk f:
    case _ W.Walk{W.Resting{s,ls,0n,room},W.End{},W.Arrived{},Nil{}} Around{d,r,keys,m,limit}: Finished{W.procedure_result(s,fields,keys)}
    case 1n+n W.Walk{W.Active{W.Fork{b,yes,no},+part,+top,+room},+code,+plan,+rest} +f:
      +n = n
      Forked{b,pause(n,W.Walk{W.Active{yes,part,top,room},code,plan,rest},fields,f),pause(n,W.Walk{W.Active{no,part,top,room},code,plan,rest},fields,f)}
    case 1n+n W.Walk{W.Active{W.Run{ls,s,st},part,top,room},code,plan,rest} Around{d,r,keys,+m,limit}:
      pause(n,W.active_step(plan,code,rest,part,ls,s,st,top,room,m),fields,Around{d,r,keys,m,limit})
    case 1n+n W.Walk{W.Active{W.Jump{d,ls,st},part,top,room},code,plan,rest} f:
      pause(n,W.active_jump(d,rest,part,ls,st,top,room),fields,f)
    case 1n+n W.Walk{W.Settling{W.Contents{S.Good{a},top,room},part,s,ls},code,plan,rest} f:
      pause(n,W.Walk{W.Resting{s,ls,top,room},code,plan,rest},W.settled_fields(part,fields,a),f)
    case 1n+n W.Walk{W.Settling{W.Values{entries,top,room},part,s,ls},code,plan,rest} f:
      pause(n,W.Walk{W.Resting{s,ls,top,room},code,plan,rest},W.from_entries(fields,entries),f)
    case 1n+n W.Walk{W.Resting{+s,+ls,+top,+room},+code,+plan,+rest} Around{d,+r,keys,+m,+limit}:
      +n = n
      Bool.pick(Stop,lends(plan),Waiting{n,plan,code,rest,s,ls,top,room,fields},
        pause(n,W.resting_step(plan,code,rest,s,ls,top,room,r,fields,m,limit),fields,Around{d,r,keys,m,limit}))
    case 1n+n W.Walk{W.Back{W.Landed{new,s},ls,top,room},code,plan,rest} f:
      pause(n,W.Walk{W.Resting{s,ls,top,room},code,plan,rest},new,f)
    case _ _ _: Astray{}

# The stop behind tests that have a known outcome on this path.
def taken(path: List<&2,Bool>, p: Stop) -> Stop:
  match path p:
    case True{} <> more Forked{_,yes,_}: taken(more,yes)
    case False{} <> more Forked{_,_,no}: taken(more,no)
    case Nil{} p: p
    case _ _: Astray{}

def waits(p: Stop) -> Bool:
  match p:
    case Waiting{_,plan,_,_,_,_,_,_,_}: lends(plan)
    case _: False{}

def running(fuel: Nat, walk: W.Walk, fields: W.Slot, f: Around) -> S.Value:
  match f:
    case Around{d,r,keys,m,limit}: W.procedure_run(d,fuel,walk,r,fields,keys,m,limit)

# The run from a stop, with the call still ahead.
def ahead(p: Stop, +f: Around) -> S.Value:
  match p:
    case Forked{b,yes,no}: S.choose(S.bit(b),ahead(yes,f),ahead(no,f))
    case Finished{v}: v
    case Waiting{fuel,plan,code,rest,s,ls,top,room,fields}: running(1n+fuel,W.Walk{W.Resting{s,ls,top,room},code,plan,rest},fields,f)
    case _: S.Fault{}

# The test that the callee's room and stack suffice.
def fits(p: Stop, f: Around) -> Bool:
  match p f:
    case Waiting{fuel,plan,code,rest,s,ls,top,room,fields} Around{d,r,keys,m,limit}: W.lend_fits(plan,code,top,room,limit)
    case _ _: False{}

# The callee alone, on what it borrows.
def lent(plan: W.Plan, code: W.Code, +s: W.Stack, ls: W.Locals, +fields: W.Slot, f: Around) -> S.Value:
  match plan code f:
    case W.LendEvents{want,k,rest} W.Call{i,n,fn,tail} Around{d,r,keys,m,limit}:
      W.emit(fn,W.event_input(W.operands(n,s),r,W.lent_fields(fields,want,[True{}])),m,k)
    case W.LendSaved{want,k,rest} W.Call{i,n,fn,tail} Around{d,r,keys,m,limit}:
      W.emit(fn,W.event_input(W.operands(n,s),r,W.lent_fields(fields,want,[True{},False{},False{},True{}])),m,k)
    case W.LendLocal{at,rest} W.Call{i,n,fn,tail} Around{d,r,keys,m,limit}:
      W.run(fn,W.event_input(W.operands(n,s),r,W.lent_fields(fields,[at],[True{}])),m)
    case W.LendBytes{k,rest} W.Call{i,+n,fn,tail} Around{d,r,keys,m,limit}:
      W.run(fn,W.patterns(W.buffer_input(n,W.operands(n,s),W.open_buffer(fields,k),W.shared_inputs(ls))),m)
    case W.LendConstant{k,rest} W.Call{i,+n,fn,tail} Around{d,r,keys,m,limit}:
      W.signed_const(fn,W.buffer_input(n,W.operands(n,s),W.open_buffer(fields,k),W.shared_inputs(ls)),m)
    case W.LendChoice{rest} W.Call{i,n,fn,tail} Around{d,r,keys,m,limit}:
      W.field_const(fn,W.choice_input(W.operands(n,s),W.buffer_only(r,fields)),m)
    case _ _ _: S.Fault{}

def callee(p: Stop, f: Around) -> S.Value:
  match p:
    case Waiting{fuel,plan,code,rest,s,ls,top,room,fields}: lent(plan,code,s,ls,fields,f)
    case _: S.Fault{}

def landing(plan: W.Plan, +fields: W.Slot, stack: W.Stack, result: S.Value) -> W.Landing:
  match plan:
    case W.LendEvents{want,k,rest}: W.land_events(result,fields,W.wanted(0n,want),stack)
    case W.LendSaved{+want,k,rest}: W.land_saved(result,fields,W.wanted(0n,want),W.wanted(3n,want),stack)
    case W.LendLocal{at,rest}: W.land_local(result,fields,at,stack)
    case W.LendBytes{k,rest}: W.land_bytes(result,fields,stack)
    case W.LendConstant{k,rest}: W.land_bytes(result,fields,stack)
    case W.LendChoice{rest}: W.land_bytes(result,fields,stack)
    case _: W.NoLanding{}

def onward(plan: W.Plan) -> W.Plan:
  match plan:
    case W.LendEvents{_,_,rest}: rest
    case W.LendSaved{_,_,rest}: rest
    case W.LendLocal{_,rest}: rest
    case W.LendBytes{_,rest}: rest
    case W.LendConstant{_,rest}: rest
    case W.LendChoice{rest}: rest
    case _: W.Arrived{}

def spent(plan: W.Plan, room: Nat) -> Nat:
  match plan:
    case W.LendLocal{_,_}: room
    case plan: Nat.sub(room,W.lent_room(plan))

# The walk behind the call, once its result is known.
def behind(+plan: W.Plan, code: W.Code, more: List<&2,W.Route>, s: W.Stack, ls: W.Locals, top: Nat, room: Nat, fields: W.Slot, result: S.Value) -> W.Walk:
  match code:
    case W.Call{i,n,fn,tail}:
      W.Walk{W.Back{landing(plan,fields,W.opened_stack(W.below(n,s)),result),ls,top,spent(plan,room)},tail,onward(plan),more}
    case _: W.broken()

def resumed(p: Stop, result: S.Value, f: Around) -> S.Value:
  match p:
    case Waiting{fuel,plan,code,rest,s,ls,top,room,+fields}: running(fuel,behind(plan,code,rest,s,ls,top,room,fields,result),fields,f)
    case _: S.Fault{}

def next(p: Stop, result: S.Value, f: Around) -> Stop:
  match p:
    case Waiting{fuel,plan,code,rest,s,ls,top,room,+fields}: pause(fuel,behind(plan,code,rest,s,ls,top,room,fields,result),fields,f)
    case _: Astray{}

def Yes(b: Bool) -> Type:
  match b:
    case True{}: Unit
    case False{}: Empty

def truly(+b: Bool, ok: {b == True{} : Bool}) -> Yes(b):
  %Equal.sym(Bool,b,True{},ok) : Yes(_)
  Unit{}

# One turn of the runner in front of a call, for any depth and frame.
def turn(+fuel: Nat, +plan: W.Plan, +i: W.Immediate, +n: Nat, +fn: W.Code, +tail: W.Code, +rest: List<&2,W.Route>, +s: W.Stack, +ls: W.Locals,
         top: Nat, +room: Nat, +fields: W.Slot, d: Nat, +r: Nat, +keys: List<&2,Nat>, +m: Nat, +limit: Nat) ->
  {W.procedure_run(d,1n+fuel,W.Walk{W.Resting{s,ls,top,room},W.Call{i,n,fn,tail},plan,rest},r,fields,keys,m,limit) ==
   W.procedure_run(d,fuel,W.resting_step(plan,W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m,limit),r,fields,keys,m,limit) : S.Value}:
  match top d:
    case 0n 0n: {==}
    case 1n+t 0n: {==}
    case 0n 1n+d: {==}
    case 1n+t 1n+d: {==}

def step(+fuel: Nat, +plan: W.Plan, +code: W.Code, +rest: List<&2,W.Route>, +s: W.Stack, +ls: W.Locals, +top: Nat, +room: Nat, +fields: W.Slot,
         +d: Nat, +r: Nat, +keys: List<&2,Nat>, +m: Nat, +limit: Nat,
         test: {W.lend_fits(plan,code,top,room,limit) == True{} : Bool}, ok: Yes(lends(plan)), call: Yes(W.lend_fits(plan,code,top,room,limit))) ->
  {ahead(Waiting{fuel,plan,code,rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}) == resumed(Waiting{fuel,plan,code,rest,s,ls,top,room,fields},callee(Waiting{fuel,plan,code,rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}:
  match plan code:
    case W.LendEvents{+want,+k,+more} W.Call{+i,+n,+fn,+tail}:
      %Equal.sym(S.Value,W.procedure_run(d,1n+fuel,W.Walk{W.Resting{s,ls,top,room},W.Call{i,n,fn,tail},W.LendEvents{want,k,more},rest},r,fields,keys,m,limit),
        W.procedure_run(d,fuel,W.resting_step(W.LendEvents{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m,limit),r,fields,keys,m,limit),
        turn(fuel,W.LendEvents{want,k,more},i,n,fn,tail,rest,s,ls,top,room,fields,d,r,keys,m,limit)) : {_ == resumed(Waiting{fuel,W.LendEvents{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendEvents{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      %Equal.sym(Bool,W.lend_fits(W.LendEvents{want,k,more},W.Call{i,n,fn,tail},top,room,limit),True{},test) :
        {W.procedure_run(d,fuel,Bool.pick(W.Walk,_,W.lend_to(W.LendEvents{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m),W.broken()),r,fields,keys,m,limit) ==
         resumed(Waiting{fuel,W.LendEvents{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendEvents{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      {==}
    case W.LendSaved{+want,+k,+more} W.Call{+i,+n,+fn,+tail}:
      %Equal.sym(S.Value,W.procedure_run(d,1n+fuel,W.Walk{W.Resting{s,ls,top,room},W.Call{i,n,fn,tail},W.LendSaved{want,k,more},rest},r,fields,keys,m,limit),
        W.procedure_run(d,fuel,W.resting_step(W.LendSaved{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m,limit),r,fields,keys,m,limit),
        turn(fuel,W.LendSaved{want,k,more},i,n,fn,tail,rest,s,ls,top,room,fields,d,r,keys,m,limit)) : {_ == resumed(Waiting{fuel,W.LendSaved{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendSaved{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      %Equal.sym(Bool,W.lend_fits(W.LendSaved{want,k,more},W.Call{i,n,fn,tail},top,room,limit),True{},test) :
        {W.procedure_run(d,fuel,Bool.pick(W.Walk,_,W.lend_to(W.LendSaved{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m),W.broken()),r,fields,keys,m,limit) ==
         resumed(Waiting{fuel,W.LendSaved{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendSaved{want,k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      {==}
    case W.LendLocal{+at,+more} W.Call{+i,+n,+fn,+tail}:
      %Equal.sym(S.Value,W.procedure_run(d,1n+fuel,W.Walk{W.Resting{s,ls,top,room},W.Call{i,n,fn,tail},W.LendLocal{at,more},rest},r,fields,keys,m,limit),
        W.procedure_run(d,fuel,W.resting_step(W.LendLocal{at,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m,limit),r,fields,keys,m,limit),
        turn(fuel,W.LendLocal{at,more},i,n,fn,tail,rest,s,ls,top,room,fields,d,r,keys,m,limit)) : {_ == resumed(Waiting{fuel,W.LendLocal{at,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendLocal{at,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      %Equal.sym(Bool,W.lend_fits(W.LendLocal{at,more},W.Call{i,n,fn,tail},top,room,limit),True{},test) :
        {W.procedure_run(d,fuel,Bool.pick(W.Walk,_,W.lend_to(W.LendLocal{at,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m),W.broken()),r,fields,keys,m,limit) ==
         resumed(Waiting{fuel,W.LendLocal{at,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendLocal{at,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      {==}
    case W.LendBytes{+k,+more} W.Call{+i,+n,+fn,+tail}:
      %Equal.sym(S.Value,W.procedure_run(d,1n+fuel,W.Walk{W.Resting{s,ls,top,room},W.Call{i,n,fn,tail},W.LendBytes{k,more},rest},r,fields,keys,m,limit),
        W.procedure_run(d,fuel,W.resting_step(W.LendBytes{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m,limit),r,fields,keys,m,limit),
        turn(fuel,W.LendBytes{k,more},i,n,fn,tail,rest,s,ls,top,room,fields,d,r,keys,m,limit)) : {_ == resumed(Waiting{fuel,W.LendBytes{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendBytes{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      %Equal.sym(Bool,W.lend_fits(W.LendBytes{k,more},W.Call{i,n,fn,tail},top,room,limit),True{},test) :
        {W.procedure_run(d,fuel,Bool.pick(W.Walk,_,W.lend_to(W.LendBytes{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m),W.broken()),r,fields,keys,m,limit) ==
         resumed(Waiting{fuel,W.LendBytes{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendBytes{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      {==}
    case W.LendConstant{+k,+more} W.Call{+i,+n,+fn,+tail}:
      %Equal.sym(S.Value,W.procedure_run(d,1n+fuel,W.Walk{W.Resting{s,ls,top,room},W.Call{i,n,fn,tail},W.LendConstant{k,more},rest},r,fields,keys,m,limit),
        W.procedure_run(d,fuel,W.resting_step(W.LendConstant{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m,limit),r,fields,keys,m,limit),
        turn(fuel,W.LendConstant{k,more},i,n,fn,tail,rest,s,ls,top,room,fields,d,r,keys,m,limit)) : {_ == resumed(Waiting{fuel,W.LendConstant{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendConstant{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      %Equal.sym(Bool,W.lend_fits(W.LendConstant{k,more},W.Call{i,n,fn,tail},top,room,limit),True{},test) :
        {W.procedure_run(d,fuel,Bool.pick(W.Walk,_,W.lend_to(W.LendConstant{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m),W.broken()),r,fields,keys,m,limit) ==
         resumed(Waiting{fuel,W.LendConstant{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendConstant{k,more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      {==}
    case W.LendChoice{+more} W.Call{+i,+n,+fn,+tail}:
      %Equal.sym(S.Value,W.procedure_run(d,1n+fuel,W.Walk{W.Resting{s,ls,top,room},W.Call{i,n,fn,tail},W.LendChoice{more},rest},r,fields,keys,m,limit),
        W.procedure_run(d,fuel,W.resting_step(W.LendChoice{more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m,limit),r,fields,keys,m,limit),
        turn(fuel,W.LendChoice{more},i,n,fn,tail,rest,s,ls,top,room,fields,d,r,keys,m,limit)) : {_ == resumed(Waiting{fuel,W.LendChoice{more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendChoice{more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      %Equal.sym(Bool,W.lend_fits(W.LendChoice{more},W.Call{i,n,fn,tail},top,room,limit),True{},test) :
        {W.procedure_run(d,fuel,Bool.pick(W.Walk,_,W.lend_to(W.LendChoice{more},W.Call{i,n,fn,tail},rest,s,ls,top,room,r,fields,m),W.broken()),r,fields,keys,m,limit) ==
         resumed(Waiting{fuel,W.LendChoice{more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},callee(Waiting{fuel,W.LendChoice{more},W.Call{i,n,fn,tail},rest,s,ls,top,room,fields},Around{d,r,keys,m,limit}),Around{d,r,keys,m,limit}) : S.Value}
      {==}
    case W.Arrived{} _: match ok:
    case W.Keep{_,_} _: match ok:
    case W.Switch{_,_} _: match ok:
    case W.Within{_,_} _: match ok:
    case W.Rebind{_,_,_,_} _: match ok:
    case W.LendSlices{_,_} _: match ok:
    case W.LendWhole{_,_,_,_,_,_} _: match ok:
    case _ W.End{}: match call:
    case _ W.Step{_,_}: match call:
    case _ W.Block{_,_}: match call:
    case _ W.Loop{_,_}: match call:
    case _ W.IfVoid{_,_}: match call:
    case _ W.IfElse{_,_,_}: match call:
    case _ W.If32{_,_,_}: match call:
    case _ W.If64{_,_,_}: match call:

# Run the caller up to the end of the call, with the result as given.
def called(p: Stop, +f: Around, +out: S.Value, +ok: {fits(p,f) == True{} : Bool}, lending: Yes(waits(p)), result: {callee(p,f) == out : S.Value}) ->
  {ahead(p,f) == resumed(p,out,f) : S.Value}:
  match p f:
    case Waiting{+fuel,+plan,+code,+rest,+s,+ls,+top,+room,+fields} Around{+d,+r,+keys,+m,+limit}:
      +here : Stop = Waiting{fuel,plan,code,rest,s,ls,top,room,fields}
      +frame : Around = Around{d,r,keys,m,limit}
      %result : {ahead(here,frame) == resumed(here,_,frame) : S.Value}
      step(fuel,plan,code,rest,s,ls,top,room,fields,d,r,keys,m,limit,ok,lending,truly(W.lend_fits(plan,code,top,room,limit),ok))
    case Forked{_,_,_} _: match lending:
    case Finished{_} _: match lending:
    case Astray{} _: match lending:

# The whole run, once its stack is known to suffice. The body stays
# opaque here, so putting the two together never opens it.
def opened(+body: W.Code, +plan: W.Plan, +ls: W.Locals, +d: Nat, +r: Nat, +at: Nat, +value: W.Slot, +rest: W.Slot, +m: Nat, +keys: List<&2,Nat>, +room: Nat, +limit: Nat, +to: S.Value,
           input: {W.get(ls,0n) == W.Record{r,0n,W.Cell{at,value,rest}} : W.Slot},
           enough: {Nat.is_le(W.stack_need(body),limit) == True{} : Bool},
           run: {W.procedure_run(d,Nat.add(W.code_size(body),W.plan_size(plan)),W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},body,plan,Nil{}},r,W.Cell{at,value,rest},keys,m,limit) == to : S.Value}) ->
  {W.run_procedure(d,body,ls,m,plan,keys,room,limit) == to : S.Value}:
  %Equal.sym(W.Slot,W.get(ls,0n),W.Record{r,0n,W.Cell{at,value,rest}},input) :
    {W.procedure_open(d,body,ls,_,m,plan,keys,room,limit) == to : S.Value}
  %Equal.sym(Bool,Nat.is_le(W.stack_need(body),limit),True{},enough) :
    {S.within(_,W.procedure_run(d,Nat.add(W.code_size(body),W.plan_size(plan)),W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},body,plan,Nil{}},r,W.Cell{at,value,rest},keys,m,limit)) == to : S.Value}
  run
