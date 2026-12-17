import Base
import ./Iteration.bend as I
import ./Semantics.bend as S
import ./Wasm.bend as W

# Keep one concrete path of a symbolic execution, including a possible
# trap. This operation is proved transparent to observation below.
def path(f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{True{},yes,no}: path(yes)
    case W.Fork{False{},yes,no}: path(no)
    case other: other

def split(+code: W.Code, +b: Bool, +yes: W.Flow, +no: W.Flow, +m: Nat) ->
  {W.exec(code,W.Fork{b,yes,no},m) == W.Fork{b,W.exec(code,yes,m),W.exec(code,no,m)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,yes,W.exec(W.End{},yes,m),Equal.sym(W.Flow,W.exec(W.End{},yes,m),yes,I.ended(yes,m))) :
        {W.Fork{b,_,no} == W.Fork{b,W.exec(W.End{},yes,m),W.exec(W.End{},no,m)} : W.Flow}
      %I.ended(no,m) :
        {W.Fork{b,W.exec(W.End{},yes,m),_} == W.Fork{b,W.exec(W.End{},yes,m),W.exec(W.End{},no,m)} : W.Flow}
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
  {path(W.exec(code,f,m)) == path(W.exec(code,path(f),m)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      +branch : W.Flow = W.Fork{True{},yes,no}
      %Equal.sym(W.Flow,W.exec(code,branch,m),W.Fork{True{},W.exec(code,yes,m),W.exec(code,no,m)},
        split(code,True{},yes,no,m)) : {path(_) == path(W.exec(code,path(yes),m)) : W.Flow}
      through(code,yes,m)
    case W.Fork{False{},+yes,+no}:
      +branch : W.Flow = W.Fork{False{},yes,no}
      %Equal.sym(W.Flow,W.exec(code,branch,m),W.Fork{False{},W.exec(code,yes,m),W.exec(code,no,m)},
        split(code,False{},yes,no,m)) : {path(_) == path(W.exec(code,path(no),m)) : W.Flow}
      through(code,no,m)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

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
