import Base
import ./Bits.bend as B
import ./Emission.bend as N
import ./Fields.bend as Y
import ./ImmediateMachine.bend as IM
import ./Leb.bend as D
import ./LebMachine.bend as LM
import ./Parts.bend as Parts
import ./ProcedureSteps.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# The compiled side of a function that calls writers one after the other
# and ends in an instruction with one number. That last call is inlined:
# short numbers are stored at once, others go to the number writer.
def written(v: S.Value, rows: List<&2,List<&2,Nat>>, on: Bool, params: Nat) -> S.Value:
  match v:
    case S.Good{S.Buffer{xs,ys}}: N.state(rows,on,S.concat(xs,ys),params)
    case _: S.Fault{}

def carried(+p: Bool, +q: Bool, +a: S.Value, +b: S.Value, +c: S.Value, +rows: List<&2,List<&2,Nat>>, +on: Bool, +params: Nat) ->
  {S.choose(S.bit(p),S.choose(S.bit(q),written(c,rows,on,params),written(b,rows,on,params)),written(a,rows,on,params)) ==
   written(S.choose(S.bit(p),S.choose(S.bit(q),c,b),a),rows,on,params) : S.Value}:
  match p q:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def joined(+xs: List<&2,Nat>, ys: List<&2,Nat>) -> {S.joined(xs,ys) == S.concat(xs,ys) : List<&2,Nat>}:
  match ys:
    case Nil{}: Equal.sym(List<&2,Nat>,S.concat(xs,Nil{}),xs,Y.empty(xs))
    case y <> more: {==}

# The bytes that the number writer leaves behind the opcode.
def slowly(+rows: List<&2,List<&2,Nat>>, +on: Bool, +params: Nat, +xs: List<&2,Nat>, +tag: Nat, +x: Nat) ->
  {N.state(rows,on,S.joined(S.concat(xs,[tag]),D.encode(10n,B.low(64n,x))),params) == N.state(rows,on,S.concat(xs,tag <> Parts.unsigned(x)),params) : S.Value}:
  +ys = D.encode(10n,B.low(64n,x))
  %Equal.sym(List<&2,Nat>,S.joined(S.concat(xs,[tag]),ys),S.concat(S.concat(xs,[tag]),ys),joined(S.concat(xs,[tag]),ys)) :
    {N.state(rows,on,_,params) == N.state(rows,on,S.concat(xs,tag <> ys),params) : S.Value}
  %Equal.sym(List<&2,Nat>,S.concat(S.concat(xs,[tag]),ys),S.concat(xs,tag <> ys),Parts.assoc(xs,[tag],ys)) :
    {N.state(rows,on,_,params) == N.state(rows,on,S.concat(xs,tag <> ys),params) : S.Value}
  {==}

def instruction(+rows: List<&2,List<&2,Nat>>, +on: Bool, +params: Nat, +xs: List<&2,Nat>, +tag: Nat, +x: Nat, +slow: S.Value,
                last: {slow == N.state(rows,on,S.concat(xs,tag <> Parts.unsigned(x)),params) : S.Value}) ->
  {LM.select(x,N.state(rows,on,S.concat(xs,[tag,LM.low(x)]),params),
     N.state(rows,on,S.concat(xs,[tag,LM.leading(x),LM.low(S.signed_shift(x,7n))]),params),slow) ==
   N.state(rows,on,S.concat(xs,tag <> Parts.unsigned(x)),params) : S.Value}:
  +a = Parts.buffer(xs,[tag,LM.low(x)])
  +b = Parts.buffer(xs,[tag,LM.leading(x),LM.low(S.signed_shift(x,7n))])
  +c = Parts.buffer(xs,tag <> Parts.unsigned(x))
  %Equal.sym(S.Value,slow,written(c,rows,on,params),last) :
    {LM.select(x,written(a,rows,on,params),written(b,rows,on,params),_) == written(c,rows,on,params) : S.Value}
  Equal.trans(S.Value,LM.select(x,written(a,rows,on,params),written(b,rows,on,params),written(c,rows,on,params)),
    written(LM.select(x,a,b,c),rows,on,params),written(c,rows,on,params),
    carried(Nat.is_ge(x,128n),Z.high(14n,x),a,b,c,rows,on,params),
    %Equal.sym(S.Value,LM.select(x,a,b,c),c,IM.opcode(xs,tag,x,c,{==})) : {written(_,rows,on,params) == written(c,rows,on,params) : S.Value}
    {==})

# The whole run of a function that also reads another record.
def beside(+body: W.Code, +plan: W.Plan, +ls: W.Locals, +r: Nat, +value: W.Slot, +rest: W.Slot, +m: Nat, +keys: List<&2,Nat>, +room: Nat, +limit: Nat, +to: S.Value,
           input: {W.get(ls,1n) == W.Record{r,0n,W.Cell{0n,value,rest}} : W.Slot},
           enough: {Nat.is_le(W.stack_need(body),limit) == True{} : Bool},
           run: {W.procedure_run(0n,Nat.add(W.code_size(body),W.plan_size(plan)),W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},body,plan,Nil{}},r,W.Cell{0n,value,rest},keys,m,limit) == to : S.Value}) ->
  {W.run_beside(1n,0n,body,ls,m,plan,keys,room,limit) == to : S.Value}:
  %Equal.sym(W.Slot,W.get(ls,1n),W.Record{r,0n,W.Cell{0n,value,rest}},input) :
    {W.procedure_open(0n,body,ls,_,m,plan,keys,room,limit) == to : S.Value}
  %Equal.sym(Bool,Nat.is_le(W.stack_need(body),limit),True{},enough) :
    {S.within(_,W.procedure_run(0n,Nat.add(W.code_size(body),W.plan_size(plan)),W.Walk{W.Resting{W.EmptyStack{},ls,0n,room},body,plan,Nil{}},r,W.Cell{0n,value,rest},keys,m,limit)) == to : S.Value}
  run
