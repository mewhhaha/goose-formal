import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F

# Following one branch of a symbolic run also commutes with the runner
# that refreshes the locals on each unrolled backedge.
def end_in(f: W.Flow, m: Nat, budget: Nat) -> {W.nested_within(W.End{},f,m,budget) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split_in(+code: W.Code, +b: Bool, +yes: W.Flow, +no: W.Flow, +m: Nat, +budget: Nat) ->
  {W.nested_within(code,W.Fork{b,yes,no},m,budget) == W.Fork{b,W.nested_within(code,yes,m,budget),W.nested_within(code,no,m,budget)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,yes,W.nested_within(W.End{},yes,m,budget),Equal.sym(W.Flow,W.nested_within(W.End{},yes,m,budget),yes,end_in(yes,m,budget))) :
        {W.Fork{b,_,no} == W.Fork{b,W.nested_within(W.End{},yes,m,budget),W.nested_within(W.End{},no,m,budget)} : W.Flow}
      %end_in(no,m,budget) :
        {W.Fork{b,W.nested_within(W.End{},yes,m,budget),_} == W.Fork{b,W.nested_within(W.End{},yes,m,budget),W.nested_within(W.End{},no,m,budget)} : W.Flow}
      {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def through_in(+code: W.Code, +f: W.Flow, +m: Nat, +budget: Nat) ->
  {F.path(W.nested_within(code,f,m,budget)) == F.path(W.nested_within(code,F.path(f),m,budget)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      +branch : W.Flow = W.Fork{True{},yes,no}
      %Equal.sym(W.Flow,W.nested_within(code,branch,m,budget),W.Fork{True{},W.nested_within(code,yes,m,budget),W.nested_within(code,no,m,budget)},
        split_in(code,True{},yes,no,m,budget)) : {F.path(_) == F.path(W.nested_within(code,F.path(yes),m,budget)) : W.Flow}
      through_in(code,yes,m,budget)
    case W.Fork{False{},+yes,+no}:
      +branch : W.Flow = W.Fork{False{},yes,no}
      %Equal.sym(W.Flow,W.nested_within(code,branch,m,budget),W.Fork{False{},W.nested_within(code,yes,m,budget),W.nested_within(code,no,m,budget)},
        split_in(code,False{},yes,no,m,budget)) : {F.path(_) == F.path(W.nested_within(code,F.path(no),m,budget)) : W.Flow}
      through_in(code,no,m,budget)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

def exec_in(+code: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, +budget: Nat, same: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.nested_within(code,f,m,budget)) == F.path(W.nested_within(code,g,m,budget)) : W.Flow}:
  %Equal.sym(W.Flow,F.path(W.nested_within(code,g,m,budget)),F.path(W.nested_within(code,F.path(g),m,budget)),through_in(code,g,m,budget)) :
    {F.path(W.nested_within(code,f,m,budget)) == _ : W.Flow}
  %same : {F.path(W.nested_within(code,f,m,budget)) == F.path(W.nested_within(code,_,m,budget)) : W.Flow}
  through_in(code,f,m,budget)

def exec(+code: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, same: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.nested_exec(code,f,m)) == F.path(W.nested_exec(code,g,m)) : W.Flow}:
  exec_in(code,f,g,m,W.scratch(),same)

def leave(+f: W.Flow, +g: W.Flow, same: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.leave(f)) == F.path(W.leave(g)) : W.Flow}:
  %Equal.sym(W.Flow,F.path(W.leave(g)),F.path(W.leave(F.path(g))),F.leaving(g)) : {F.path(W.leave(f)) == _ : W.Flow}
  %same : {F.path(W.leave(f)) == F.path(W.leave(_)) : W.Flow}
  F.leaving(f)
