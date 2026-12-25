import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# The run of a procedure once its stack is known to suffice. The body and
# the plan stay variables here. Joining the check and the run therefore
# never evaluates either of them.
def begun(+depth: Nat, +body: W.Code, +ls: W.Locals, +m: Nat, +plan: W.Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat,
          +record: Nat, +fields: W.Slot) -> S.Value:
  W.procedure_run(depth,Nat.add(W.code_size(body),W.plan_size(plan)),
    W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},body,plan,Nil{}},record,fields,keys,m,limit)

def joined(+depth: Nat, +body: W.Code, +ls: W.Locals, +base: W.Slot, +m: Nat, +plan: W.Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat,
           +record: Nat, +offset: Nat, +value: W.Slot, +rest: W.Slot, +to: S.Value,
           input: {base == W.Record{record,0n,W.Cell{offset,value,rest}} : W.Slot},
           fits: {Nat.is_le(W.stack_need(body),limit) == True{} : Bool},
           run: {begun(depth,body,ls,m,plan,keys,room,limit,record,W.Cell{offset,value,rest}) == to : S.Value}) ->
  {W.procedure_open(depth,body,ls,base,m,plan,keys,room,limit) == to : S.Value}:
  %Equal.sym(W.Slot,base,W.Record{record,0n,W.Cell{offset,value,rest}},input) :
    {W.procedure_open(depth,body,ls,_,m,plan,keys,room,limit) == to : S.Value}
  %Equal.sym(Bool,Nat.is_le(W.stack_need(body),limit),True{},fits) :
    {S.within(_,begun(depth,body,ls,m,plan,keys,room,limit,record,W.Cell{offset,value,rest})) == to : S.Value}
  run

# The two statements name the runner itself. The kernel then compares them
# with a goal by their arguments, without running either side.
def opened(+depth: Nat, +body: W.Code, +ls: W.Locals, +m: Nat, +plan: W.Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat,
           +record: Nat, +offset: Nat, +value: W.Slot, +rest: W.Slot, +to: S.Value,
           input: {W.get(ls,0n) == W.Record{record,0n,W.Cell{offset,value,rest}} : W.Slot},
           fits: {Nat.is_le(W.stack_need(body),limit) == True{} : Bool},
           run: {begun(depth,body,ls,m,plan,keys,room,limit,record,W.Cell{offset,value,rest}) == to : S.Value}) ->
  {W.run_procedure(depth,body,ls,m,plan,keys,room,limit) == to : S.Value}:
  joined(depth,body,ls,W.get(ls,0n),m,plan,keys,room,limit,record,offset,value,rest,to,input,fits,run)

def opened_beside(+at: Nat, +depth: Nat, +body: W.Code, +ls: W.Locals, +m: Nat, +plan: W.Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat,
           +record: Nat, +offset: Nat, +value: W.Slot, +rest: W.Slot, +to: S.Value,
           input: {W.get(ls,at) == W.Record{record,0n,W.Cell{offset,value,rest}} : W.Slot},
           fits: {Nat.is_le(W.stack_need(body),limit) == True{} : Bool},
           run: {begun(depth,body,ls,m,plan,keys,room,limit,record,W.Cell{offset,value,rest}) == to : S.Value}) ->
  {W.run_beside(at,depth,body,ls,m,plan,keys,room,limit) == to : S.Value}:
  joined(depth,body,ls,W.get(ls,at),m,plan,keys,room,limit,record,offset,value,rest,to,input,fits,run)

# The same for several written records, whose joined result is taken apart.
def opened_joined(+sizes: List<&2,Nat>, +at: Nat, +depth: Nat, +body: W.Code, +ls: W.Locals, +m: Nat, +plan: W.Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat,
           +record: Nat, +offset: Nat, +value: W.Slot, +rest: W.Slot, +to: S.Value,
           input: {W.get(ls,at) == W.Record{record,0n,W.Cell{offset,value,rest}} : W.Slot},
           fits: {Nat.is_le(W.stack_need(body),limit) == True{} : Bool},
           run: {W.split_records(sizes,begun(depth,body,ls,m,plan,keys,room,limit,record,W.Cell{offset,value,rest})) == to : S.Value}) ->
  {W.run_joined(sizes,at,depth,body,ls,m,plan,keys,room,limit) == to : S.Value}:
  +whole : S.Value = begun(depth,body,ls,m,plan,keys,room,limit,record,W.Cell{offset,value,rest})
  %Equal.sym(S.Value,W.run_beside(at,depth,body,ls,m,plan,keys,room,limit),whole,
      opened_beside(at,depth,body,ls,m,plan,keys,room,limit,record,offset,value,rest,whole,input,fits,{==})) :
    {W.split_records(sizes,_) == to : S.Value}
  run

def opened_module(+depth: Nat, +body: W.Code, +ls: W.Locals, +m: Nat, +plan: W.Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat,
           +record: Nat, +offset: Nat, +value: W.Slot, +rest: W.Slot, +to: S.Value,
           input: {W.module_record(ls) == W.Record{record,0n,W.Cell{offset,value,rest}} : W.Slot},
           fits: {Nat.is_le(W.stack_need(body),limit) == True{} : Bool},
           run: {begun(depth,body,ls,m,plan,keys,room,limit,record,W.Cell{offset,value,rest}) == to : S.Value}) ->
  {W.run_module(depth,body,ls,m,plan,keys,room,limit) == to : S.Value}:
  joined(depth,body,ls,W.module_record(ls),m,plan,keys,room,limit,record,offset,value,rest,to,input,fits,run)

# A run is proved with its parts spelled out. Each of them equals the
# part of the compiled function, which is not looked at again.
def spelled(+depth: Nat, +body: W.Code, +ls: W.Locals, +m: Nat, +plan: W.Plan, +keys: List<&2,Nat>, +room: Nat, +limit: Nat,
            +record: Nat, +fields: W.Slot, +fuel: Nat, +code: W.Code, +inputs: W.Locals, +order: W.Plan, +to: S.Value,
            turns: {fuel == Nat.add(W.code_size(body),W.plan_size(plan)) : Nat}, same: {code == body : W.Code},
            given: {inputs == ls : W.Locals}, planned: {order == plan : W.Plan},
            run: {W.procedure_run(depth,fuel,W.Walk{W.Resting{W.EmptyStack{},inputs,0n,room},code,order,Nil{}},record,fields,keys,m,limit) == to : S.Value}) ->
  {begun(depth,body,ls,m,plan,keys,room,limit,record,fields) == to : S.Value}:
  %turns : {W.procedure_run(depth,_,W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},body,plan,Nil{}},record,fields,keys,m,limit) == to : S.Value}
  %same : {W.procedure_run(depth,fuel,W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},_,plan,Nil{}},record,fields,keys,m,limit) == to : S.Value}
  %given : {W.procedure_run(depth,fuel,W.Walk{W.Resting{W.EmptyStack{},_,0n,room},code,plan,Nil{}},record,fields,keys,m,limit) == to : S.Value}
  %planned : {W.procedure_run(depth,fuel,W.Walk{W.Resting{W.EmptyStack{},inputs,0n,room},code,_,Nil{}},record,fields,keys,m,limit) == to : S.Value}
  run

# Both sides of a test, each proved on its own.
def both(+test: S.Value, +a: S.Value, +b: S.Value, +c: S.Value, +d: S.Value, yes: {a == b : S.Value}, no: {c == d : S.Value}) ->
  {S.choose(test,a,c) == S.choose(test,b,d) : S.Value}:
  %yes : {S.choose(test,a,c) == S.choose(test,_,d) : S.Value}
  %no : {S.choose(test,a,c) == S.choose(test,a,_) : S.Value}
  {==}
