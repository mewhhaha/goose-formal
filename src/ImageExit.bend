import Base
import ./Wasm.bend as W
import ./ImageCode.bend as C
import ./SelectedFlow.bend as F
import ./CallPath.bend as P
import ./CodeSplit.bend as A
import ./Target.bend as T
import ./ImageFrame.bend as H

def restore(+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,x: W.Slot,m: Nat) -> W.Flow:
  W.exec(A.after(4n,T.cc_image_fields_body()),W.push(x,ls,W.EmptyStack{},H.state(ys)),m)

def unlock(+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat,+b: Bool,
           saved: {W.get(ls,3n) == W.Saved{} : W.Slot}) ->
  {H.finish(H.exit(W.Jump{0n,W.SetAt{2n,W.Flag{b},ls},H.state(ys)},m)) == H.end(ys,Some{b}) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,3n),W.Saved{},saved) :
    {H.finish(restore(ys,W.SetAt{2n,W.Flag{b},ls},_,m)) == H.end(ys,Some{b}) : W.Flow}
  {==}

def stop(+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat, saved: {W.get(ls,3n) == W.Saved{} : W.Slot}) ->
  {H.done(W.Jump{1n,ls,H.state(ys)},m) == H.end(ys,Some{False{}}) : W.Flow}:
  unlock(ys,ls,m,False{},saved)

def hit(+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+m: Nat, saved: {W.get(ls,3n) == W.Saved{} : W.Slot}) ->
  {H.done(W.Jump{2n,W.SetAt{2n,W.Flag{True{}},ls},H.state(ys)},m) == H.end(ys,Some{True{}}) : W.Flow}:
  unlock(ys,ls,m,True{},saved)

def drop(+f: W.Flow,+g: W.Flow,same: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.leave(f)) == F.path(W.leave(g)) : W.Flow}:
  +a = F.path(W.leave(f))
  +b = F.path(W.leave(g))
  +c = F.path(W.leave(F.path(g)))
  Equal.trans(W.Flow,a,c,b,F.leave(f,F.path(g),same),Equal.sym(W.Flow,b,c,F.leaving(g)))

def transfer(+f: W.Flow,+g: W.Flow,+r: W.Flow,+m: Nat,
             same: {F.path(f) == F.path(g) : W.Flow}, ok: {H.done(g,m) == r : W.Flow}) ->
  {H.done(f,m) == r : W.Flow}:
  +post = A.after(39n,C.main())
  +x = W.exec(post,W.leave(W.leave(f)),m)
  +y = W.exec(post,W.leave(W.leave(g)),m)
  H.use(H.leave(f,m),H.leave(g,m),r,P.block(A.after(3n,T.cc_image_fields_body()),x,y,m,
    P.block(post,W.leave(f),W.leave(g),m,drop(f,g,same))),ok)

def cross(+f: W.Flow,+g: W.Flow,+r: W.Flow,+m: Nat,
          same: {F.path(f) == F.path(g) : W.Flow}, ok: {H.finish(H.exit(g,m)) == r : W.Flow}) ->
  {H.finish(H.exit(f,m)) == r : W.Flow}:
  H.use(H.exit(f,m),H.exit(g,m),r,P.block(A.after(3n,T.cc_image_fields_body()),f,g,m,same),ok)

def branch(+b: Bool,+f: W.Flow,+g: W.Flow,+m: Nat,+yes: W.Flow,+no: W.Flow,
           left: {H.done(f,m) == yes : W.Flow},right: {H.done(g,m) == no : W.Flow}) ->
  {H.done(W.Fork{b,f,g},m) == Bool.pick(W.Flow,b,yes,no) : W.Flow}:
  match b:
    case True{}: left
    case False{}: right
