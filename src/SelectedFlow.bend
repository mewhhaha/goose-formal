import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# Keep one concrete path of a symbolic execution, including a possible
# trap. This operation is proved transparent to observation below.
def path(f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{b,yes,no}: Bool.pick(W.Flow,b,path(yes),path(no))
    case other: other

def end_in(f: W.Flow, m: Nat, budget: Nat) -> {W.limited_in(W.End{},f,m,10n,budget) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split_in(+code: W.Code, +b: Bool, +yes: W.Flow, +no: W.Flow, +m: Nat, +budget: Nat) ->
  {W.limited_in(code,W.Fork{b,yes,no},m,10n,budget) == W.Fork{b,W.limited_in(code,yes,m,10n,budget),W.limited_in(code,no,m,10n,budget)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,yes,W.limited_in(W.End{},yes,m,10n,budget),Equal.sym(W.Flow,W.limited_in(W.End{},yes,m,10n,budget),yes,end_in(yes,m,budget))) :
        {W.Fork{b,_,no} == W.Fork{b,W.limited_in(W.End{},yes,m,10n,budget),W.limited_in(W.End{},no,m,10n,budget)} : W.Flow}
      %end_in(no,m,budget) :
        {W.Fork{b,W.limited_in(W.End{},yes,m,10n,budget),_} == W.Fork{b,W.limited_in(W.End{},yes,m,10n,budget),W.limited_in(W.End{},no,m,10n,budget)} : W.Flow}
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
  {path(W.limited_in(code,f,m,10n,budget)) == path(W.limited_in(code,path(f),m,10n,budget)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      +branch : W.Flow = W.Fork{True{},yes,no}
      %Equal.sym(W.Flow,W.limited_in(code,branch,m,10n,budget),W.Fork{True{},W.limited_in(code,yes,m,10n,budget),W.limited_in(code,no,m,10n,budget)},
        split_in(code,True{},yes,no,m,budget)) : {path(_) == path(W.limited_in(code,path(yes),m,10n,budget)) : W.Flow}
      through_in(code,yes,m,budget)
    case W.Fork{False{},+yes,+no}:
      +branch : W.Flow = W.Fork{False{},yes,no}
      %Equal.sym(W.Flow,W.limited_in(code,branch,m,10n,budget),W.Fork{False{},W.limited_in(code,yes,m,10n,budget),W.limited_in(code,no,m,10n,budget)},
        split_in(code,False{},yes,no,m,budget)) : {path(_) == path(W.limited_in(code,path(no),m,10n,budget)) : W.Flow}
      through_in(code,no,m,budget)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

def split(+code: W.Code, +b: Bool, +yes: W.Flow, +no: W.Flow, +m: Nat) ->
  {W.exec(code,W.Fork{b,yes,no},m) == W.Fork{b,W.exec(code,yes,m),W.exec(code,no,m)} : W.Flow}:
  split_in(code,b,yes,no,m,W.scratch())

def through(+code: W.Code, +f: W.Flow, +m: Nat) ->
  {path(W.exec(code,f,m)) == path(W.exec(code,path(f),m)) : W.Flow}:
  through_in(code,f,m,W.scratch())

def exec_in(+code: W.Code, +f: W.Flow, +m: Nat, +g: W.Flow, +budget: Nat, ok: {path(f) == g : W.Flow}) ->
  {path(W.limited_in(code,f,m,10n,budget)) == path(W.limited_in(code,g,m,10n,budget)) : W.Flow}:
  %ok : {path(W.limited_in(code,f,m,10n,budget)) == path(W.limited_in(code,_,m,10n,budget)) : W.Flow}
  through_in(code,f,m,budget)

def leaving(+f: W.Flow) ->
  {path(W.leave(f)) == path(W.leave(path(f))) : W.Flow}:
  match f:
    case W.Fork{True{},yes,no}: leaving(yes)
    case W.Fork{False{},yes,no}: leaving(no)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

law observe:
  for +f: W.Flow
  {W.observe(f) == W.observe(path(f)) : S.Value}

def observe(f):
  match f:
    case W.Fork{True{},yes,no}: observe(yes)
    case W.Fork{False{},yes,no}: observe(no)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

def exec(+code: W.Code, +f: W.Flow, +m: Nat, +g: W.Flow, ok: {path(f) == g : W.Flow}) ->
  {path(W.exec(code,f,m)) == path(W.exec(code,g,m)) : W.Flow}:
  %ok : {path(W.exec(code,f,m)) == path(W.exec(code,_,m)) : W.Flow}
  through(code,f,m)

def leave(+f: W.Flow, +g: W.Flow, ok: {path(f) == g : W.Flow}) ->
  {path(W.leave(f)) == path(W.leave(g)) : W.Flow}:
  %ok : {path(W.leave(f)) == path(W.leave(_)) : W.Flow}
  leaving(f)

def result(+f: W.Flow, +g: W.Flow, ok: {path(f) == g : W.Flow}) ->
  {W.observe(f) == W.observe(g) : S.Value}:
  %ok : {W.observe(f) == W.observe(_) : S.Value}
  observe(f)
