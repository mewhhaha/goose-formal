import Base
import ./ScanFlow.bend as I
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R

def through(+code: W.Code,+f: W.Flow,+m: Nat) ->
  {F.path(I.run(code,f,m)) == F.path(I.run(code,F.path(f),m)) : W.Flow}:
  match f:
    case W.Fork{True{},+l,+r}:
      %Equal.sym(W.Flow,I.run(code,W.Fork{True{},l,r},m),W.Fork{True{},I.run(code,l,m),I.run(code,r,m)},I.split(code,True{},l,r,m)) :
        {F.path(_) == F.path(I.run(code,F.path(l),m)) : W.Flow}
      through(code,l,m)
    case W.Fork{False{},+l,+r}:
      %Equal.sym(W.Flow,I.run(code,W.Fork{False{},l,r},m),W.Fork{False{},I.run(code,l,m),I.run(code,r,m)},I.split(code,False{},l,r,m)) :
        {F.path(_) == F.path(I.run(code,F.path(r),m)) : W.Flow}
      through(code,r,m)
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}
    case W.Trap{}: {==}

def same(+code: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(I.run(code,f,m)) == F.path(I.run(code,g,m)) : W.Flow}:
  %Equal.sym(W.Flow,F.path(I.run(code,f,m)),F.path(I.run(code,F.path(f),m)),through(code,f,m)) :
    {_ == F.path(I.run(code,g,m)) : W.Flow}
  %Equal.sym(W.Flow,F.path(f),F.path(g),ok) : {F.path(I.run(code,_,m)) == F.path(I.run(code,g,m)) : W.Flow}
  Equal.sym(W.Flow,F.path(I.run(code,g,m)),F.path(I.run(code,F.path(g),m)),through(code,g,m))

def leave(+f: W.Flow,+g: W.Flow,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.leave(f)) == F.path(W.leave(g)) : W.Flow}:
  Equal.trans(W.Flow,F.path(W.leave(f)),F.path(W.leave(F.path(g))),F.path(W.leave(g)),
    F.leave(f,F.path(g),ok),Equal.sym(W.Flow,F.path(W.leave(g)),F.path(W.leave(F.path(g))),F.leaving(g)))

# The first exit is the short-circuit target. Two more labels
# separate the failure block from the next-link load.
def post(reject: W.Code,next: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  I.run(next,W.leave(W.leave(I.run(reject,W.leave(f),m))),m)

def exits(+reject: W.Code,+next: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,
          eq: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(post(reject,next,f,m)) == F.path(post(reject,next,g,m)) : W.Flow}:
  +x = I.run(reject,W.leave(f),m)
  +y = I.run(reject,W.leave(g),m)
  same(next,W.leave(W.leave(x)),W.leave(W.leave(y)),m,
    leave(W.leave(x),W.leave(y),leave(x,y,same(reject,W.leave(f),W.leave(g),m,leave(f,g,eq)))))

def then(+code: W.Code,+reject: W.Code,+next: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,
         eq: {F.path(f) == g : W.Flow}) ->
  {F.path(post(reject,next,I.run(code,f,m),m)) == F.path(post(reject,next,I.run(code,g,m),m)) : W.Flow}:
  %eq : {F.path(post(reject,next,I.run(code,f,m),m)) == F.path(post(reject,next,I.run(code,_,m),m)) : W.Flow}
  exits(reject,next,I.run(code,f,m),I.run(code,F.path(f),m),m,through(code,f,m))

# Child execution has fresh private parameters, the shared caller base
# and the currently selected receiver. Its return restores caller locals.
def child(code: W.Code,p: W.Slot,k: Nat,base: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  ls : W.Locals = W.SetAt{0n,p,W.SetAt{1n,W.Long{k},base}}
  W.iteration(code,ls,R.state(ys),m)

def selected(+f: W.Flow,+ls: W.Locals,+answer: W.Flow,ok: {R.finish(f) == answer : W.Flow}) ->
  {F.path(W.resume(f,ls)) == R.bind(answer,ls) : W.Flow}:
  %ok : {F.path(W.resume(f,ls)) == R.bind(_,ls) : W.Flow}
  R.resume(f,ls)
