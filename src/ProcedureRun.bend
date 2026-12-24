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
