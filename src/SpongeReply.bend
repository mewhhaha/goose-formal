import Base
import ./CallPath.bend as C
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SpongeStage.bend as G
import ./Wasm.bend as W

# Who observes the end of the byte sponge. It runs alone, or a caller
# regains its own locals and leaves three blocks without another write.
type Reader is Data:
  Alone{}
  Caller{locals: W.Locals}

def leaving() -> W.Code: W.Step{W.Br{0n},W.End{}}

def left(f: W.Flow, +ls: W.Locals, +m: Nat, +l: Nat, +u: Nat) -> W.Flow:
  W.limited_in(leaving(),W.leave(W.leave(W.resume(f,ls))),m,l,u)

def reply(q: Reader, f: W.Flow, +m: Nat, +l: Nat, +u: Nat) -> S.Value:
  match q:
    case Alone{}: W.observe(W.leave(f))
    case Caller{+ls}: W.observe(W.leave(left(W.leave(f),ls,m,l,u)))

def resuming(+f: W.Flow, +ls: W.Locals) -> {F.path(W.resume(f,ls)) == F.path(W.resume(F.path(f),ls)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}: resuming(yes,ls)
    case W.Fork{False{},+yes,+no}: resuming(no,ls)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def resumed(+f: W.Flow, +g: W.Flow, +ls: W.Locals, +ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.resume(f,ls)) == F.path(W.resume(g,ls)) : W.Flow}:
  +a = F.path(W.resume(f,ls))
  %Equal.sym(W.Flow,F.path(W.resume(g,ls)),F.path(W.resume(F.path(g),ls)),resuming(g,ls)) : {a == _ : W.Flow}
  %ok : {a == F.path(W.resume(_,ls)) : W.Flow}
  resuming(f,ls)

# Only the selected path matters to either reader.
def shown(+q: Reader, +x: W.Flow, +y: W.Flow, +m: Nat, +l: Nat, +u: Nat, +ok: {F.path(x) == F.path(y) : W.Flow}) ->
  {reply(q,x,m,l,u) == reply(q,y,m,l,u) : S.Value}:
  match q:
    case Alone{}: C.observe(W.leave(x),W.leave(y),G.leaving(x,y,ok))
    case Caller{+ls}:
      +a = W.leave(W.resume(W.leave(x),ls))
      +b = W.leave(W.resume(W.leave(y),ls))
      C.observe(W.leave(left(W.leave(x),ls,m,l,u)),W.leave(left(W.leave(y),ls,m,l,u)),
        G.leaving(left(W.leave(x),ls,m,l,u),left(W.leave(y),ls,m,l,u),
          G.within(leaving(),a,b,m,l,u,
            G.leaving(W.resume(W.leave(x),ls),W.resume(W.leave(y),ls),resumed(W.leave(x),W.leave(y),ls,G.leaving(x,y,ok))))))
