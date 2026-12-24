import Base
import ./SizeReturn.bend as Y
import ./Wasm.bend as W
import ./ImageRule.bend as D
import ./ImageCode.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as R
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./Target.bend as T

# A standalone search has plain read-only rows. A nested one must
# recover the header's original length and load the current rows through
# Revising. The final execution theorem fixes the actual entry state.
def table(+a: Y.ABI,+ys: List<&2,List<&2,Nat>>) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,T.image_mutable(),Y.initial(a),ys)

def owner(+a: Y.ABI,xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> W.Slot:
  Y.headers(a,xs,table(a,ys))

def state(ys: List<&2,List<&2,Nat>>) -> W.State:
  Bool.pick(W.State,T.image_mutable(),Y.state(ys),W.Plain{W.Saved{}})

def start(+ys: List<&2,List<&2,Nat>>,ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state(ys)}

def params(top: Bool,p: W.Slot,i: Nat,base: W.Locals) -> W.Locals:
  match top:
    case True{}: W.SetAt{1n,W.Long{i},W.SetAt{0n,p,base}}
    case False{}: W.SetAt{0n,p,W.SetAt{1n,W.Long{i},base}}

# At return only the private locals are dead. Keep the entire operand
# stack and machine state so callers must prove they are restored.
def project(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,s,st}: W.Run{W.BaseLocals{},s,st}
    case other: other

def finish(f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{b,x,y}: Bool.pick(W.Flow,b,finish(x),finish(y))
    case other: project(other)

def answer(+ys: List<&2,List<&2,Nat>>,ls: W.Locals,r: Maybe<&2,Bool>) -> W.Flow:
  match r:
    case None{}: W.Trap{}
    case Some{b}: W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},state(ys)}

def end(+ys: List<&2,List<&2,Nat>>,r: Maybe<&2,Bool>) -> W.Flow:
  answer(ys,W.BaseLocals{},r)

def selected(+f: W.Flow) ->
  {finish(f) == project(F.path(f)) : W.Flow}:
  match f:
    case W.Fork{True{},l,r}: selected(l)
    case W.Fork{False{},l,r}: selected(r)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def use(+f: W.Flow,+g: W.Flow,+r: W.Flow,ok: {F.path(f) == F.path(g) : W.Flow},done: {finish(g) == r : W.Flow}) ->
  {finish(f) == r : W.Flow}:
  %Equal.sym(W.Flow,finish(f),project(F.path(f)),selected(f)) : {_ == r : W.Flow}
  %Equal.sym(W.Flow,F.path(f),F.path(g),ok) : {project(_) == r : W.Flow}
  %selected(g) : {_ == r : W.Flow}
  done

def resume(+f: W.Flow,+ls: W.Locals) ->
  {F.path(W.resume(f,ls)) == W.resume(finish(f),ls) : W.Flow}:
  match f:
    case W.Fork{True{},l,r}: resume(l,ls)
    case W.Fork{False{},l,r}: resume(r,ls)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def bind(+ys: List<&2,List<&2,Nat>>,+r: Maybe<&2,Bool>,+ls: W.Locals) ->
  {W.resume(end(ys,r),ls) == answer(ys,ls,r) : W.Flow}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def call(+ys: List<&2,List<&2,Nat>>,+f: W.Flow,+ls: W.Locals,+r: Maybe<&2,Bool>,done: {finish(f) == end(ys,r) : W.Flow}) ->
  {F.path(W.resume(f,ls)) == answer(ys,ls,r) : W.Flow}:
  %Equal.sym(W.Flow,F.path(W.resume(f,ls)),W.resume(finish(f),ls),resume(f,ls)) :
    {_ == answer(ys,ls,r) : W.Flow}
  %Equal.sym(W.Flow,finish(f),end(ys,r),done) : {W.resume(_,ls) == answer(ys,ls,r) : W.Flow}
  bind(ys,r,ls)

def Query(+s: S.Schedule,+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+i: Nat -> @+top: Bool -> @+base: W.Locals ->
  {finish(W.exec(C.code(s),start(ys,params(top,owner(a,xs,ys),i,base)),m)) ==
   end(ys,D.run(s,xs,ys,R.At{i})) : W.Flow}

def exit(f: W.Flow,m: Nat) -> W.Flow:
  W.exec(A.after(3n,T.cc_image_fields_body()),W.leave(f),m)

def leave(f: W.Flow,+m: Nat) -> W.Flow:
  exit(W.exec(A.after(39n,C.main()),W.leave(W.leave(f)),m),m)

def done(f: W.Flow,m: Nat) -> W.Flow:
  finish(leave(f,m))

def at(+ys: List<&2,List<&2,Nat>>,ls: W.Locals,j: R.Cursor) -> W.Flow:
  match j:
    case R.NoFields{}: start(ys,W.SetAt{6n,W.Limit{True{},0n},ls})
    case R.At{i}: start(ys,W.SetAt{6n,W.Long{i},ls})
    case R.Outside{}: W.Trap{}

def Loop(+s: S.Schedule,+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ls: W.Locals -> @+j: R.Cursor -> @p: {W.get(ls,0n) == owner(a,xs,ys) : W.Slot} ->
  @saved: {W.get(ls,3n) == W.Saved{} : W.Slot} ->
  {done(W.exec(C.code(s),at(ys,ls,j),m),m) == end(ys,D.run(s,xs,ys,j)) : W.Flow}
