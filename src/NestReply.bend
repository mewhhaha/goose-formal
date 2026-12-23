import Base
import ./Wasm.bend as W
import ./NestFrame.bend as H
import ./SelectedFlow.bend as F

# The answer of a call, on top of the caller's own locals.
def resumed(+f: W.Flow, +ls: W.Locals) -> {F.path(W.resume(f,ls)) == W.resume(H.finish(f),ls) : W.Flow}:
  match f:
    case W.Fork{True{},l,r}: resumed(l,ls)
    case W.Fork{False{},l,r}: resumed(r,ls)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def bound(r: Maybe<&2,Bool>, +ls: W.Locals) -> {W.resume(H.end(r),ls) == H.answer(ls,r) : W.Flow}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def call(+f: W.Flow, +ls: W.Locals, +r: Maybe<&2,Bool>, ok: {H.finish(f) == H.end(r) : W.Flow}) ->
  {F.path(W.resume(f,ls)) == H.answer(ls,r) : W.Flow}:
  %bound(r,ls) : {F.path(W.resume(f,ls)) == _ : W.Flow}
  %ok : {F.path(W.resume(f,ls)) == W.resume(_,ls) : W.Flow}
  resumed(f,ls)

def settled(+ls: W.Locals, r: Maybe<&2,Bool>) -> {F.path(H.answer(ls,r)) == H.answer(ls,r) : W.Flow}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def call_path(+f: W.Flow, +ls: W.Locals, +r: Maybe<&2,Bool>, ok: {H.finish(f) == H.end(r) : W.Flow}) ->
  {F.path(W.resume(f,ls)) == F.path(H.answer(ls,r)) : W.Flow}:
  %Equal.sym(W.Flow,F.path(H.answer(ls,r)),H.answer(ls,r),settled(ls,r)) : {F.path(W.resume(f,ls)) == _ : W.Flow}
  call(f,ls,r,ok)
