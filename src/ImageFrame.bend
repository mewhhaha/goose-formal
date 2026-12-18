import Base
import ./Wasm.bend as W
import ./ImageRule.bend as D
import ./ImageCode.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as R
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./Target.bend as T

type ABI is Data:
  Header{record: Nat,links: Nat,nodes: Nat,data: Nat,types: Nat}

def addr(a: ABI,k: Nat) -> Nat:
  match a k:
    case Header{r,_,_,_,_} 0n: r
    case Header{_,x,_,_,_} 1n: x
    case Header{_,_,h,_,_} 2n: h
    case Header{_,_,_,y,_} 3n: y
    case Header{_,_,_,_,g} _: g

def owner(+a: ABI,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> W.Slot:
  W.get(T.inputs(xs,ys,0n,addr(a,0n),addr(a,1n),addr(a,2n),addr(a,3n),addr(a,4n)),0n)

def state() -> W.State:
  W.Plain{W.Saved{}}

def start(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state()}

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

def answer(ls: W.Locals,r: Maybe<&2,Bool>) -> W.Flow:
  match r:
    case None{}: W.Trap{}
    case Some{b}: W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},state()}

def end(r: Maybe<&2,Bool>) -> W.Flow:
  answer(W.BaseLocals{},r)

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

def bind(+r: Maybe<&2,Bool>,+ls: W.Locals) ->
  {W.resume(end(r),ls) == answer(ls,r) : W.Flow}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def call(+f: W.Flow,+ls: W.Locals,+r: Maybe<&2,Bool>,done: {finish(f) == end(r) : W.Flow}) ->
  {F.path(W.resume(f,ls)) == answer(ls,r) : W.Flow}:
  %Equal.sym(W.Flow,F.path(W.resume(f,ls)),W.resume(finish(f),ls),resume(f,ls)) :
    {_ == answer(ls,r) : W.Flow}
  %Equal.sym(W.Flow,finish(f),end(r),done) : {W.resume(_,ls) == answer(ls,r) : W.Flow}
  bind(r,ls)

def live(f: W.Flow) -> W.Locals:
  match f:
    case W.Fork{b,x,y}: Bool.pick(W.Locals,b,live(x),live(y))
    case W.Run{ls,s,st}: ls
    case _: W.BaseLocals{}

def restore(f: W.Flow,ls: W.Locals) -> W.Flow:
  match f:
    case W.Run{_,s,st}: W.Run{ls,s,st}
    case other: other

def observe(+f: W.Flow) -> {W.observe(f) == W.observe(restore(finish(f),live(f))) : S.Value}:
  match f:
    case W.Fork{True{},yes,no}: observe(yes)
    case W.Fork{False{},yes,no}: observe(no)
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def result(+ls: W.Locals,+r: Maybe<&2,Bool>) -> {W.observe(restore(end(r),ls)) == D.value(r) : S.Value}:
  match r:
    case None{}: {==}
    case Some{b}: {==}

def publish(+f: W.Flow,+r: Maybe<&2,Bool>,ok: {finish(f) == end(r) : W.Flow}) ->
  {W.observe(f) == D.value(r) : S.Value}:
  %Equal.sym(S.Value,W.observe(f),W.observe(restore(finish(f),live(f))),observe(f)) : {_ == D.value(r) : S.Value}
  %Equal.sym(W.Flow,finish(f),end(r),ok) : {W.observe(restore(_,live(f))) == D.value(r) : S.Value}
  result(live(f),r)

def Query(+s: S.Schedule,+a: ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+i: Nat -> @+top: Bool -> @+base: W.Locals ->
  {finish(W.exec(C.code(s),start(params(top,owner(a,xs,ys),i,base)),m)) ==
   end(D.run(s,xs,ys,R.At{i})) : W.Flow}

def exit(f: W.Flow,m: Nat) -> W.Flow:
  W.exec(A.after(3n,T.code()),W.leave(f),m)

def leave(f: W.Flow,+m: Nat) -> W.Flow:
  exit(W.exec(A.after(39n,C.main()),W.leave(W.leave(f)),m),m)

def done(f: W.Flow,m: Nat) -> W.Flow:
  finish(leave(f,m))

def at(ls: W.Locals,j: R.Cursor) -> W.Flow:
  match j:
    case R.NoFields{}: start(W.SetAt{6n,W.Limit{True{},0n},ls})
    case R.At{i}: start(W.SetAt{6n,W.Long{i},ls})
    case R.Outside{}: W.Trap{}

def Loop(+s: S.Schedule,+a: ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ls: W.Locals -> @+j: R.Cursor -> @p: {W.get(ls,0n) == owner(a,xs,ys) : W.Slot} ->
  @saved: {W.get(ls,3n) == W.Saved{} : W.Slot} ->
  {done(W.exec(C.code(s),at(ls,j),m),m) == end(D.run(s,xs,ys,j)) : W.Flow}
