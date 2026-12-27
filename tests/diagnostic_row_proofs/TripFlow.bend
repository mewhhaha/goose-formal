import Base
import ./SelectedFlow.bend as G
import ./Wasm.bend as W

# Select the active path in either loop runner. The choice of loop
# handler and frame budget is fixed throughout a straight-line fragment.
def inner(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,code: W.Code,f: W.Flow,m: Nat) -> W.Flow:
  W.machine(~handler,code,f,m,limit,limit,budget)

def ended(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,f: W.Flow,m: Nat) -> {inner(~handler,limit,budget,W.End{},f,m) == f : W.Flow}:
  match f:
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{x,st}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,+code: W.Code,+b: Bool,+yes: W.Flow,+no: W.Flow,+m: Nat) ->
  {inner(~handler,limit,budget,code,W.Fork{b,yes,no},m) == W.Fork{b,inner(~handler,limit,budget,code,yes,m),inner(~handler,limit,budget,code,no,m)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,inner(~handler,limit,budget,W.End{},yes,m),yes,ended(~handler,limit,budget,yes,m)) :
        {W.Fork{b,yes,no} == W.Fork{b,_,inner(~handler,limit,budget,W.End{},no,m)} : W.Flow}
      %Equal.sym(W.Flow,inner(~handler,limit,budget,W.End{},no,m),no,ended(~handler,limit,budget,no,m)) : {W.Fork{b,yes,no} == W.Fork{b,yes,_} : W.Flow}
      {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def through(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,+code: W.Code,+f: W.Flow,+m: Nat) -> {G.path(inner(~handler,limit,budget,code,f,m)) == G.path(inner(~handler,limit,budget,code,G.path(f),m)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      %Equal.sym(W.Flow,inner(~handler,limit,budget,code,W.Fork{True{},yes,no},m),W.Fork{True{},inner(~handler,limit,budget,code,yes,m),inner(~handler,limit,budget,code,no,m)},split(~handler,limit,budget,code,True{},yes,no,m)) :
        {G.path(_) == G.path(inner(~handler,limit,budget,code,G.path(yes),m)) : W.Flow}
      through(~handler,limit,budget,code,yes,m)
    case W.Fork{False{},+yes,+no}:
      %Equal.sym(W.Flow,inner(~handler,limit,budget,code,W.Fork{False{},yes,no},m),W.Fork{False{},inner(~handler,limit,budget,code,yes,m),inner(~handler,limit,budget,code,no,m)},split(~handler,limit,budget,code,False{},yes,no,m)) :
        {G.path(_) == G.path(inner(~handler,limit,budget,code,G.path(no),m)) : W.Flow}
      through(~handler,limit,budget,code,no,m)
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{x,st}: {==}
    case W.Trap{}: {==}

def exec(~handler: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow,
          +limit: Nat,+budget: Nat,+code: W.Code,+f: W.Flow,+m: Nat,+g: W.Flow,ok: {G.path(f) == g : W.Flow}) ->
  {G.path(inner(~handler,limit,budget,code,f,m)) == G.path(inner(~handler,limit,budget,code,g,m)) : W.Flow}:
  %ok : {G.path(inner(~handler,limit,budget,code,f,m)) == G.path(inner(~handler,limit,budget,code,_,m)) : W.Flow}
  through(~handler,limit,budget,code,f,m)
