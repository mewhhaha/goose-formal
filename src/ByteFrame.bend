import Base
import ./Backedge.bend as E
import ./ByteClass.bend as D
import ./FieldMachine.bend as F
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

def ops() -> W.Code:
  E.body(T.code())

# In the enclosing block the exit following the loop calls the
# setter with false. Retain the actual callee and its operands.
def after(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Loop{body,end},tail}: tail
    case W.Block{inner,tail}: E.found(after(inner),after(tail))
    case W.Step{op,tail}: after(tail)
    case W.Call{i,arity,callee,tail}: after(tail)
    case W.If32{yes,no,tail}: after(tail)
    case W.If64{yes,no,tail}: after(tail)
    case W.IfVoid{yes,tail}: after(tail)
    case _: W.End{}

def apply(code: W.Code,f: W.Flow,m: Nat,limit: Nat) -> W.Flow:
  W.limited_in(code,f,m,limit,48n)

def finish(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,flow: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  sent = apply(after(T.code()),W.leave(flow),m,limit)
  done : W.Code = W.Step{W.Get{2n},W.End{}}
  W.revision_result(apply(done,W.leave(sent),m,limit),5n,S.Good{D.record(xs,ys)})

def state(ys: List<&2,List<&2,Nat>>) -> W.State:
  W.Revising{W.Saved{},ys,0n,W.Unknown{}}

def resume(+n: Nat, ys: List<&2,List<&2,Nat>>, ls: W.Locals, +m: Nat) -> W.Flow:
  W.rounds(n,ops(),W.scheduled(n,ops(),ls,state(ys),m),m)

def run(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, n: Nat, ls: W.Locals, +m: Nat, +limit: Nat) -> S.Value:
  finish(xs,ys,apply(W.End{},resume(n,ys,ls,m),m,limit),m,limit)

def tree(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, p: Nat, d: Nat,h: Nat,e: Nat,a: Nat) -> W.Slot:
  W.get(T.word_inputs(xs,ys,i,False{},p,d,h,e,a),0n)

def registers(record: W.Slot,i: Nat,j: Nat,+ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Long{j},
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{i},W.SetAt{0n,record,ls}}}}}}}}}

def start(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +i: Nat, j: Nat, p: Nat,d: Nat,h: Nat,e: Nat,a: Nat,
          ls: W.Locals) -> W.Locals:
  registers(tree(xs,ys,i,p,d,h,e,a),i,j,ls)

def setter(code: W.Code) -> W.Code:
  match code:
    case W.Step{op,tail}: setter(tail)
    case W.Call{i,4n,callee,tail}: callee
    case _: W.End{}

def advance(code: W.Code) -> W.Code:
  match code:
    case W.Step{op,tail}: advance(tail)
    case W.Block{body,tail}: tail
    case _: W.End{}

def args(record: W.Slot,i: Nat,v: Bool) -> W.Stack:
  W.Push{W.Flag{v},W.Push{W.Long{0n},W.Push{W.Long{i},W.Push{record,W.EmptyStack{}}}}}

def enter(record: W.Slot,i: Nat,v: Bool,global: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.enter(4n,args(record,i,v),global,state(ys))

def save(d: Nat) -> W.Code:
  W.Step{W.Set{2n},W.Step{W.Br{d},W.End{}}}

def nested(code: W.Code, flow: W.Flow, m: Nat) -> W.Flow:
  W.machine(~W.nested,code,flow,m,0n,0n,0n)

def publish(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, r: W.Slot, i: Nat, v: Bool,
            global: W.Locals, ls: W.Locals, +m: Nat, +limit: Nat, n: Nat) -> S.Value:
  match v:
    case False{}:
      x = enter(r,i,False{},global,ys)
      set = W.resume(apply(setter(after(T.code())),x,m,limit),ls)
      end = apply(save(0n),set,m,limit)
      done : W.Code = W.Step{W.Get{2n},W.End{}}
      W.revision_result(apply(done,W.leave(end),m,limit),5n,S.Good{D.record(xs,ys)})
    case True{}:
      x = enter(r,i,True{},global,ys)
      set = W.resume(nested(setter(after(T.code())),x,m),ls)
      end = nested(save(3n),set,m)
      next = nested(advance(ops()),W.leave(end),m)
      finish(xs,ys,W.rounds(n,ops(),next,m),m,limit)

def policy(f: Bool) -> W.Locals:
  W.FlagAt{96n,52n,1n,f,W.BaseLocals{}}

def call(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool, +v: Bool,
         p: Nat,d: Nat,h: Nat,e: Nat,a: Nat,+m: Nat,limit: Nat,n: Nat,ls: W.Locals) ->
  {publish(xs,ys,tree(xs,ys,i,p,d,h,e,a),i,v,policy(f),ls,m,limit,n) == F.machine(xs,ys,i,f,v) : S.Value}:
  match v n:
    case True{} 0n: {==}
    case True{} 1n+k: {==}
    case False{} _: {==}
