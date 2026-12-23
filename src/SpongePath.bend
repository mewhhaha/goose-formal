import Base
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./Wasm.bend as W

# One loop trip runs without frames of its own. Keep the chosen path of a
# symbolic execution, as SelectedFlow does for a whole function.
def step(code: W.Code, f: W.Flow, m: Nat) -> W.Flow:
  W.machine(~W.nested,code,f,m,0n,0n,0n)

def end(f: W.Flow, m: Nat) -> {step(W.End{},f,m) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split(+code: W.Code, +b: Bool, +yes: W.Flow, +no: W.Flow, +m: Nat) ->
  {step(code,W.Fork{b,yes,no},m) == W.Fork{b,step(code,yes,m),step(code,no,m)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,step(W.End{},yes,m),yes,end(yes,m)) : {W.Fork{b,yes,no} == W.Fork{b,_,step(W.End{},no,m)} : W.Flow}
      %Equal.sym(W.Flow,step(W.End{},no,m),no,end(no,m)) : {W.Fork{b,yes,no} == W.Fork{b,yes,_} : W.Flow}
      {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,c,d}: {==}
    case W.If64{a,c,d}: {==}
    case W.IfVoid{a,c}: {==}
    case W.IfElse{a,c,d}: {==}
    case W.Call{i,n,f,t}: {==}

def through(+code: W.Code, +f: W.Flow, +m: Nat) ->
  {F.path(step(code,f,m)) == F.path(step(code,F.path(f),m)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      %Equal.sym(W.Flow,step(code,W.Fork{True{},yes,no},m),W.Fork{True{},step(code,yes,m),step(code,no,m)},split(code,True{},yes,no,m)) :
        {F.path(_) == F.path(step(code,F.path(yes),m)) : W.Flow}
      through(code,yes,m)
    case W.Fork{False{},+yes,+no}:
      %Equal.sym(W.Flow,step(code,W.Fork{False{},yes,no},m),W.Fork{False{},step(code,yes,m),step(code,no,m)},split(code,False{},yes,no,m)) :
        {F.path(_) == F.path(step(code,F.path(no),m)) : W.Flow}
      through(code,no,m)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

# The same for the trips that follow.
def rounds(+k: Nat, +body: W.Code, +f: W.Flow, +m: Nat) ->
  {F.path(W.rounds(k,body,f,m)) == F.path(W.rounds(k,body,F.path(f),m)) : W.Flow}:
  match k f:
    case 0n W.Fork{True{},+yes,+no}: rounds(0n,body,yes,m)
    case 0n W.Fork{False{},+yes,+no}: rounds(0n,body,no,m)
    case 0n W.Run{locals,stack,state}: {==}
    case 0n W.Jump{0n,locals,state}: {==}
    case 0n W.Jump{1n+d,locals,state}: {==}
    case 0n W.Exited{value,state}: {==}
    case 0n W.Trap{}: {==}
    case 1n+ +i W.Fork{True{},+yes,+no}: rounds(1n+i,body,yes,m)
    case 1n+ +i W.Fork{False{},+yes,+no}: rounds(1n+i,body,no,m)
    case 1n+ +i W.Run{locals,stack,state}: {==}
    case 1n+ +i W.Jump{0n,locals,state}: {==}
    case 1n+ +i W.Jump{1n+d,locals,state}: {==}
    case 1n+ +i W.Exited{value,state}: {==}
    case 1n+ +i W.Trap{}: {==}
