import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F

# Following one branch of a symbolic run also commutes with the runner
# that refreshes the locals on each unrolled backedge.
def end(f: W.Flow, m: Nat) -> {W.nested_exec(W.End{},f,m) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split(+code: W.Code, +b: Bool, +yes: W.Flow, +no: W.Flow, +m: Nat) ->
  {W.nested_exec(code,W.Fork{b,yes,no},m) == W.Fork{b,W.nested_exec(code,yes,m),W.nested_exec(code,no,m)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,yes,W.nested_exec(W.End{},yes,m),Equal.sym(W.Flow,W.nested_exec(W.End{},yes,m),yes,end(yes,m))) :
        {W.Fork{b,_,no} == W.Fork{b,W.nested_exec(W.End{},yes,m),W.nested_exec(W.End{},no,m)} : W.Flow}
      %end(no,m) :
        {W.Fork{b,W.nested_exec(W.End{},yes,m),_} == W.Fork{b,W.nested_exec(W.End{},yes,m),W.nested_exec(W.End{},no,m)} : W.Flow}
      {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def through(+code: W.Code, +f: W.Flow, +m: Nat) ->
  {F.path(W.nested_exec(code,f,m)) == F.path(W.nested_exec(code,F.path(f),m)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      +branch : W.Flow = W.Fork{True{},yes,no}
      %Equal.sym(W.Flow,W.nested_exec(code,branch,m),W.Fork{True{},W.nested_exec(code,yes,m),W.nested_exec(code,no,m)},
        split(code,True{},yes,no,m)) : {F.path(_) == F.path(W.nested_exec(code,F.path(yes),m)) : W.Flow}
      through(code,yes,m)
    case W.Fork{False{},+yes,+no}:
      +branch : W.Flow = W.Fork{False{},yes,no}
      %Equal.sym(W.Flow,W.nested_exec(code,branch,m),W.Fork{False{},W.nested_exec(code,yes,m),W.nested_exec(code,no,m)},
        split(code,False{},yes,no,m)) : {F.path(_) == F.path(W.nested_exec(code,F.path(no),m)) : W.Flow}
      through(code,no,m)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}


def exec(+code: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, same: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.nested_exec(code,f,m)) == F.path(W.nested_exec(code,g,m)) : W.Flow}:
  %Equal.sym(W.Flow,F.path(W.nested_exec(code,g,m)),F.path(W.nested_exec(code,F.path(g),m)),through(code,g,m)) :
    {F.path(W.nested_exec(code,f,m)) == _ : W.Flow}
  %same : {F.path(W.nested_exec(code,f,m)) == F.path(W.nested_exec(code,_,m)) : W.Flow}
  through(code,f,m)

def leave(+f: W.Flow, +g: W.Flow, same: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.leave(f)) == F.path(W.leave(g)) : W.Flow}:
  %Equal.sym(W.Flow,F.path(W.leave(g)),F.path(W.leave(F.path(g))),F.leaving(g)) : {F.path(W.leave(f)) == _ : W.Flow}
  %same : {F.path(W.leave(f)) == F.path(W.leave(_)) : W.Flow}
  F.leaving(f)
