import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SizeClass.bend as D
import ./SelectedFlow.bend as F
import ./Target.bend as T

# The two headers stay fixed across all calls. Mutable loads and stores
# use the current table in Revising, which can differ from its header.
type ABI is Data:
  Header{record: Nat,links: Nat,nodes: Nat,data: Nat,types: Nat,initial: List<&2,List<&2,Nat>>}

def addr(a: ABI,k: Nat) -> Nat:
  match a k:
    case Header{r,_,_,_,_,_} 0n: r
    case Header{_,x,_,_,_,_} 1n: x
    case Header{_,_,h,_,_,_} 2n: h
    case Header{_,_,_,y,_,_} 3n: y
    case Header{_,_,_,_,g,_} _: g

def initial(a: ABI) -> List<&2,List<&2,Nat>>:
  match a:
    case Header{_,_,_,_,_,xs}: xs

def headers(+a: ABI,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> W.Slot:
  W.get(T.headers(xs,ys,0n,addr(a,0n),addr(a,1n),addr(a,2n),addr(a,3n),addr(a,4n)),0n)

def owner(+a: ABI,xs: List<&2,List<&2,Nat>>) -> W.Slot:
  headers(a,xs,initial(a))

def state(ys: List<&2,List<&2,Nat>>) -> W.State:
  W.Revising{W.Saved{},ys,0n,W.Unknown{}}

def start(ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Run{ls,W.EmptyStack{},state(ys)}

def value(i: Nat) -> W.Stack:
  W.Push{W.Long{i},W.EmptyStack{}}

def end(r: D.Reply) -> W.Flow:
  match r:
    case D.Failed{}: W.Trap{}
    case D.Sized{c,ys}: W.Run{W.BaseLocals{},value(D.size(c)),state(ys)}

# Retain the output stack and all state, discarding only private locals.
# A branch that escapes the function is distinct from a trap.
def project(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,s,st}: W.Run{W.BaseLocals{},W.returned(s),st}
    case other: other

def finish(f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{b,x,y}: Bool.pick(W.Flow,b,finish(x),finish(y))
    case other: project(other)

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

def bind(f: W.Flow,caller: W.Locals) -> W.Flow:
  match f:
    case W.Run{ls,s,st}: W.Run{caller,s,st}
    case W.Exited{v,st}: W.Run{caller,W.Push{v,W.EmptyStack{}},st}
    case _: W.Trap{}

def observe(f: W.Flow,key: Nat,record: S.Value) -> S.Value:
  match f:
    case W.Run{ls,s,st}: W.revision_value(s,st,key,record)
    case _: S.Fault{}

def resume(+f: W.Flow,+ls: W.Locals) ->
  {F.path(W.resume(f,ls)) == bind(finish(f),ls) : W.Flow}:
  match f:
    case W.Fork{True{},l,r}: resume(l,ls)
    case W.Fork{False{},l,r}: resume(r,ls)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def result(+f: W.Flow,+key: Nat,+record: S.Value) ->
  {W.revision_result(f,key,record) == observe(finish(f),key,record) : S.Value}:
  match f:
    case W.Fork{True{},l,r}: result(l,key,record)
    case W.Fork{False{},l,r}: result(r,key,record)
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}

def call(+f: W.Flow,+ls: W.Locals,+r: D.Reply,ok: {finish(f) == end(r) : W.Flow}) ->
  {F.path(W.resume(f,ls)) == bind(end(r),ls) : W.Flow}:
  %ok : {F.path(W.resume(f,ls)) == bind(_,ls) : W.Flow}
  resume(f,ls)

def outcome(+r: D.Reply,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) ->
  {observe(end(r),5n,S.Good{D.record(xs,ys)}) == D.value(xs,r) : S.Value}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{c,rows}: {==}

def publish(+f: W.Flow,+r: D.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {finish(f) == end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{D.record(xs,ys)}) == D.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),observe(finish(f),5n,input),D.value(xs,r),result(f,5n,input),
    (%Equal.sym(W.Flow,finish(f),end(r),ok) : {observe(_,5n,input) == D.value(xs,r) : S.Value}
      outcome(r,xs,ys)))
