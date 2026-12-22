import Base
import ./ScanFlow.bend as I
import ./Wasm.bend as W
import ./SizeReturn.bend as R
import ./Semantics.bend as S

# Retain all loop-carried slots, the alias save and the complete mutable state.
type View is Data:
  FlatBad{}
  FlatFault{}
  FlatBack{p: W.Slot,i: W.Slot,j: W.Slot,b: W.Slot,ok: W.Slot,alias: W.Slot,state: W.State}
  FlatExit{p: W.Slot,i: W.Slot,j: W.Slot,b: W.Slot,ok: W.Slot,alias: W.Slot,state: W.State}

def view(f: W.Flow) -> View:
  match f:
    case W.Fork{b,x,y}: Bool.pick(View,b,view(x),view(y))
    case W.Trap{}: FlatFault{}
    case W.Jump{0n,+ls,st}: FlatBack{W.get(ls,0n),W.get(ls,1n),W.get(ls,5n),W.get(ls,6n),W.get(ls,7n),W.get(ls,8n),st}
    case W.Jump{1n,+ls,st}: FlatExit{W.get(ls,0n),W.get(ls,1n),W.get(ls,5n),W.get(ls,6n),W.get(ls,7n),W.get(ls,8n),st}
    case _: FlatBad{}

def back(p: W.Slot,i: Nat,j: Nat,b: Bool,ys: List<&2,List<&2,Nat>>) -> View:
  FlatBack{p,W.Long{i},W.Full32{j},W.Flag{b},W.Flag{True{}},W.Flag{False{}},R.state(ys)}

def exit(p: W.Slot,i: Nat,j: Nat,b: Bool,ok: Bool,ys: List<&2,List<&2,Nat>>) -> View:
  FlatExit{p,W.Long{i},W.Full32{j},W.Flag{b},W.Flag{ok},W.Flag{False{}},R.state(ys)}

# Contexts are the outstanding continuations and labels inside one W.iteration.
type Context is Data:
  FlatDone{}
  FlatNext{body: W.Code,rest: Context}
  FlatClose{rest: Context}

def see(ctx: Context,f: W.Flow,+m: Nat) -> View:
  match ctx:
    case FlatDone{}: view(f)
    case FlatNext{body,rest}: see(rest,I.run(body,f,m),m)
    case FlatClose{rest}: see(rest,W.leave(f),m)

def fork(+ctx: Context,+b: Bool,+x: W.Flow,+y: W.Flow,+m: Nat) ->
  {see(ctx,W.Fork{b,x,y},m) == Bool.pick(View,b,see(ctx,x,m),see(ctx,y,m)) : View}:
  match ctx:
    case FlatDone{}: {==}
    case FlatClose{+rest}: fork(rest,b,W.leave(x),W.leave(y),m)
    case FlatNext{+body,+rest}:
      %Equal.sym(W.Flow,I.run(body,W.Fork{b,x,y},m),W.Fork{b,I.run(body,x,m),I.run(body,y,m)},I.split(body,b,x,y,m)) :
        {see(rest,_,m) == Bool.pick(View,b,see(rest,I.run(body,x,m),m),see(rest,I.run(body,y,m),m)) : View}
      fork(rest,b,I.run(body,x,m),I.run(body,y,m),m)

def resume(+ctx: Context,+f: W.Flow,+ls: W.Locals,+m: Nat) ->
  {see(ctx,W.resume(f,ls),m) == see(ctx,R.bind(R.finish(f),ls),m) : View}:
  match f:
    case W.Fork{True{},+x,+y}:
      Equal.trans(View,see(ctx,W.Fork{True{},W.resume(x,ls),W.resume(y,ls)},m),see(ctx,W.resume(x,ls),m),
        see(ctx,R.bind(R.finish(x),ls),m),fork(ctx,True{},W.resume(x,ls),W.resume(y,ls),m),resume(ctx,x,ls,m))
    case W.Fork{False{},+x,+y}:
      Equal.trans(View,see(ctx,W.Fork{False{},W.resume(x,ls),W.resume(y,ls)},m),see(ctx,W.resume(y,ls),m),
        see(ctx,R.bind(R.finish(y),ls),m),fork(ctx,False{},W.resume(x,ls),W.resume(y,ls),m),resume(ctx,y,ls,m))
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def result(v: W.Slot,zs: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{v,W.EmptyStack{}},R.state(zs)}

def use(+ctx: Context,+f: W.Flow,+ls: W.Locals,+m: Nat,+v: W.Slot,+zs: List<&2,List<&2,Nat>>,
        ok: {R.finish(f) == result(v,zs) : W.Flow}) ->
  {see(ctx,W.resume(f,ls),m) == see(ctx,W.Run{ls,W.Push{v,W.EmptyStack{}},R.state(zs)},m) : View}:
  %ok : {see(ctx,W.resume(f,ls),m) == see(ctx,R.bind(_,ls),m) : View}
  resume(ctx,f,ls,m)
