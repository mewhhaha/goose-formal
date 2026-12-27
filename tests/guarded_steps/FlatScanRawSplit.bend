import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./FlatScanOuter.bend as O
import ./SelectedFlow.bend as F
import ./Wasm.bend as W

def rebuild(c: W.Code) -> W.Code:
  J.emit(J.prefix(c),W.End{})

def complete(+c: W.Code) -> {rebuild(c) == c : W.Code}:
  match c:
    case W.End{}: {==}
    case W.Step{+i,+t}: O.head(J.PlainOp{i},rebuild(t),t,complete(t))
    case W.Block{+b,+t}: O.head(J.EnterBlock{b},rebuild(t),t,complete(t))
    case W.Loop{+b,+t}: O.head(J.EnterLoop{b},rebuild(t),t,complete(t))
    case W.Call{+i,+a,+b,+t}: O.head(J.DirectCall{i,a,b},rebuild(t),t,complete(t))
    case W.If32{+a,+b,+t}: O.head(J.EnterIf32{a,b},rebuild(t),t,complete(t))
    case W.If64{+a,+b,+t}: O.head(J.EnterIf64{a,b},rebuild(t),t,complete(t))
    case W.IfElse{+a,+b,+t}: O.head(J.EnterIfElse{a,b},rebuild(t),t,complete(t))
    case W.IfVoid{+a,+t}: O.head(J.EnterIfVoid{a},rebuild(t),t,complete(t))

def run(c: W.Code,f: W.Flow,m: Nat,n: Nat) -> W.Flow:
  F.path(W.limited(c,f,m,n))

# Compose one selected execution with its exact successor. This also
# covers a trap or an exit before the end of the prefix.
def follow(+c: W.Code,+k: Nat,+f: W.Flow,+g: W.Flow,+m: Nat,+n: Nat,
           part: {run(A.take(k,c,W.End{}),f,m,n) == g : W.Flow}) ->
  {run(c,f,m,n) == run(A.after(k,c),g,m,n) : W.Flow}:
  +body = A.take(k,c,W.End{})
  +tail = A.after(k,c)
  +out = run(tail,g,m,n)
  +prefix = J.prefix(body)
  +step = W.limited(J.emit(prefix,W.End{}),f,m,n)
  %O.restore(k,c) : {run(_,f,m,n) == out : W.Flow}
  %Equal.sym(W.Flow,W.limited(J.emit(prefix,tail),f,m,n),W.limited(tail,step,m,n),J.compose_at(prefix,tail,f,m,n)) :
    {F.path(_) == out : W.Flow}
  %Equal.sym(W.Code,rebuild(body),body,complete(body)) :
    {run(tail,W.limited(_,f,m,n),m,n) == out : W.Flow}
  F.exec_at(tail,W.limited(body,f,m,n),m,n,g,part)

def jump(+tail: W.Code,+d: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+n: Nat) ->
  {run(tail,W.Jump{d,ls,st},m,n) == W.Jump{d,ls,st} : W.Flow}:
  %J.jump_at(tail,m,d,ls,st,n) : {F.path(_) == W.Jump{d,ls,st} : W.Flow}
  {==}

def trap(+tail: W.Code,+m: Nat,+n: Nat) ->
  {run(tail,W.Trap{},m,n) == W.Trap{} : W.Flow}:
  %J.stop_at(tail,m,n) : {F.path(_) == W.Trap{} : W.Flow}
  {==}
