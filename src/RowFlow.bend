import Base
import ./Wasm.bend as W
import ./Target.bend as T
import ./Backedge.bend as Edge
import ./Iteration.bend as I

def ops() -> W.Code:
  Edge.body(T.code())

def execute(frame: Bool, ops: W.Code, f: W.Flow, m: Nat, +total: Nat) -> W.Flow:
  match frame:
    case True{}: W.machine(~W.copy_loop,ops,f,m,total,total,W.scratch())
    case False{}: W.limited(ops,f,m,total)

def ended(frame: Bool, +f: W.Flow, +m: Nat, +total: Nat) ->
  {execute(frame,W.End{},f,m,total) == f : W.Flow}:
  match frame f:
    case False{} +v: I.ended_with(v,m,total)
    case True{} W.Run{_,_,_}: {==}
    case True{} W.Jump{_,_,_}: {==}
    case True{} W.Fork{_,_,_}: {==}
    case True{} W.Exited{_,_}: {==}
    case True{} W.Trap{}: {==}

def miss(result: Nat, value: W.Instr) -> W.Code:
  W.Step{value,W.Step{W.Set{result},W.Step{W.Br{0n},W.End{}}}}

def restore(sp: Nat, fp: Nat, code: W.Code) -> W.Code:
  W.Step{W.Get{sp},W.Step{W.WriteSP{},W.Step{W.Get{fp},W.Step{W.WriteFrame{},code}}}}

def flow(frame: Bool, size: Nat, +n: Nat, ls: W.Locals, copied: W.Slot, +m: Nat) -> W.Flow:
  match frame:
    case True{}:
      init : W.State = W.Copying{W.Saved{},size,copied}
      W.copy_rounds(n,ops(),W.copy_step(n,ops(),ls,init,m),m)
    case False{}: I.run(n,ops(),ls,m)
