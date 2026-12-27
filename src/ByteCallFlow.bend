import Base
import ./ByteCallCode.bend as C
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./FrameOwner.bend as M
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./SlotKind.bend as K
import ./Wasm.bend as W

# The caller resumes with its own registers, one flag and the current
# type table, or the program has stopped.
def shut(r: H.Reply,ls: W.Locals) -> W.Flow:
  match r:
    case H.Failed{}: W.Trap{}
    case H.Flagged{b,ys}: W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},C.state(ys)}

def Proper(v: S.Value) -> Type:
  match v:
    case S.Good{S.Word{_}}: Empty
    case _: Unit

def proper(xs: List<&2,List<&2,Nat>>,r: H.Reply) -> Proper(H.value(xs,r)):
  match r:
    case H.Failed{}: Unit{}
    case H.Flagged{b,ys}: Unit{}

def never(-T: Type,bad: Empty) -> T:
  match bad:

def odd(-T: Type,+xs: List<&2,List<&2,Nat>>,+r: H.Reply,ok: {S.word(0n) == H.value(xs,r) : S.Value}) -> T:
  never(T,%Equal.sym(S.Value,S.word(0n),H.value(xs,r),ok) : Proper(_) proper(xs,r))

def answered(+xs: List<&2,List<&2,Nat>>,+r: H.Reply,+v: S.Value,ok: {v == H.value(xs,r) : S.Value}) -> {M.reply(v) == r : H.Reply}:
  %Equal.sym(S.Value,v,H.value(xs,r),ok) : {M.reply(_) == r : H.Reply}
  M.back(xs,r)

def named(+a: K.Name,+b: K.Name,+c: K.Name,+t: W.Slot,+p: W.Slot,+u: W.Slot,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+ls: W.Locals,+r: H.Reply,
          x: {t == K.slot(a,t) : W.Slot},y: {p == K.slot(b,p) : W.Slot},z: {u == K.slot(c,u) : W.Slot},
          ok: {C.result(xs,ys,a,b,c) == H.value(xs,r) : S.Value}) ->
  {W.Run{ls,W.returned(W.Push{t,W.EmptyStack{}}),W.Revising{p,ys,0n,u}} == shut(r,ls) : W.Flow}:
  match a b c:
    case K.Bit{+v} K.Kept{} K.Nothing{}:
      %Equal.sym(W.Slot,t,W.Flag{v},x) : {W.Run{ls,W.returned(W.Push{_,W.EmptyStack{}}),W.Revising{p,ys,0n,u}} == shut(r,ls) : W.Flow}
      %Equal.sym(W.Slot,p,W.Saved{},y) : {W.Run{ls,W.Push{W.Flag{v},W.EmptyStack{}},W.Revising{_,ys,0n,u}} == shut(r,ls) : W.Flow}
      %Equal.sym(W.Slot,u,W.Unknown{},z) : {W.Run{ls,W.Push{W.Flag{v},W.EmptyStack{}},W.Revising{W.Saved{},ys,0n,_}} == shut(r,ls) : W.Flow}
      %answered(xs,r,S.Good{D.keep(xs,ys,v)},ok) : {shut(H.Flagged{v,ys},ls) == shut(_,ls) : W.Flow}
      {==}
    case K.Kept{} _ _: odd({W.Run{ls,W.returned(W.Push{t,W.EmptyStack{}}),W.Revising{p,ys,0n,u}} == shut(r,ls) : W.Flow},xs,r,ok)
    case K.Nothing{} _ _: odd({W.Run{ls,W.returned(W.Push{t,W.EmptyStack{}}),W.Revising{p,ys,0n,u}} == shut(r,ls) : W.Flow},xs,r,ok)
    case K.Other{} _ _: odd({W.Run{ls,W.returned(W.Push{t,W.EmptyStack{}}),W.Revising{p,ys,0n,u}} == shut(r,ls) : W.Flow},xs,r,ok)
    case K.Bit{_} K.Bit{_} _: odd({W.Run{ls,W.returned(W.Push{t,W.EmptyStack{}}),W.Revising{p,ys,0n,u}} == shut(r,ls) : W.Flow},xs,r,ok)
    case K.Bit{_} K.Nothing{} _: odd({W.Run{ls,W.returned(W.Push{t,W.EmptyStack{}}),W.Revising{p,ys,0n,u}} == shut(r,ls) : W.Flow},xs,r,ok)
    case K.Bit{_} K.Other{} _: odd({W.Run{ls,W.returned(W.Push{t,W.EmptyStack{}}),W.Revising{p,ys,0n,u}} == shut(r,ls) : W.Flow},xs,r,ok)
    case K.Bit{_} K.Kept{} K.Bit{_}: odd({W.Run{ls,W.returned(W.Push{t,W.EmptyStack{}}),W.Revising{p,ys,0n,u}} == shut(r,ls) : W.Flow},xs,r,ok)
    case K.Bit{_} K.Kept{} K.Kept{}: odd({W.Run{ls,W.returned(W.Push{t,W.EmptyStack{}}),W.Revising{p,ys,0n,u}} == shut(r,ls) : W.Flow},xs,r,ok)
    case K.Bit{_} K.Kept{} K.Other{}: odd({W.Run{ls,W.returned(W.Push{t,W.EmptyStack{}}),W.Revising{p,ys,0n,u}} == shut(r,ls) : W.Flow},xs,r,ok)

def landed(+s: W.Stack,+st: W.State,+old: W.Locals,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+r: H.Reply,
           ok: {C.answer(xs,s,st) == H.value(xs,r) : S.Value}) ->
  {G.path(W.resume(W.Run{old,s,st},ls)) == shut(r,ls) : W.Flow}:
  match s st:
    case W.Push{t,W.EmptyStack{}} W.Revising{p,ys,0n,u}:
      named(K.kind(t),K.kind(p),K.kind(u),t,p,u,xs,ys,ls,r,K.exact(t),K.exact(p),K.exact(u),ok)
    case W.EmptyStack{} _: odd({G.path(W.resume(W.Run{old,W.EmptyStack{},st},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.Push{a,b}} _: odd({G.path(W.resume(W.Run{old,W.Push{t,W.Push{a,b}},st},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.EmptyStack{}} W.Revising{p,ys,1n+n,u}: odd({G.path(W.resume(W.Run{old,W.Push{t,W.EmptyStack{}},W.Revising{p,ys,1n+n,u}},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.EmptyStack{}} W.Linking{a,b,c,d}: odd({G.path(W.resume(W.Run{old,W.Push{t,W.EmptyStack{}},W.Linking{a,b,c,d}},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.EmptyStack{}} W.Plain{a}: odd({G.path(W.resume(W.Run{old,W.Push{t,W.EmptyStack{}},W.Plain{a}},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.EmptyStack{}} W.FinalAppend{a,b,c}: odd({G.path(W.resume(W.Run{old,W.Push{t,W.EmptyStack{}},W.FinalAppend{a,b,c}},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.EmptyStack{}} W.Copying{a,b,c}: odd({G.path(W.resume(W.Run{old,W.Push{t,W.EmptyStack{}},W.Copying{a,b,c}},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.EmptyStack{}} W.WordFrame{a,b,c}: odd({G.path(W.resume(W.Run{old,W.Push{t,W.EmptyStack{}},W.WordFrame{a,b,c}},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.EmptyStack{}} W.Editing{a,b}: odd({G.path(W.resume(W.Run{old,W.Push{t,W.EmptyStack{}},W.Editing{a,b}},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.EmptyStack{}} W.Writing{a,b,c,d,e,f,g}: odd({G.path(W.resume(W.Run{old,W.Push{t,W.EmptyStack{}},W.Writing{a,b,c,d,e,f,g}},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.EmptyStack{}} W.Borrowed{a,b,c}: odd({G.path(W.resume(W.Run{old,W.Push{t,W.EmptyStack{}},W.Borrowed{a,b,c}},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.EmptyStack{}} W.Returning{a,b,c,d}: odd({G.path(W.resume(W.Run{old,W.Push{t,W.EmptyStack{}},W.Returning{a,b,c,d}},ls)) == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Push{t,W.EmptyStack{}} W.Stores{a,b}: odd({G.path(W.resume(W.Run{old,W.Push{t,W.EmptyStack{}},W.Stores{a,b}},ls)) == shut(r,ls) : W.Flow},xs,r,ok)

# A completed call, whatever path it took through its own code.
def resumed(+f: W.Flow,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+r: H.Reply,ok: {C.observe(xs,f) == H.value(xs,r) : S.Value}) ->
  {G.path(W.resume(f,ls)) == shut(r,ls) : W.Flow}:
  match f:
    case W.Fork{True{},x,y}: resumed(x,xs,ls,r,ok)
    case W.Fork{False{},x,y}: resumed(y,xs,ls,r,ok)
    case W.Run{old,s,st}: landed(s,st,old,xs,ls,r,ok)
    case W.Trap{}:
      %answered(xs,r,S.Fault{},ok) : {W.Trap{} == shut(_,ls) : W.Flow}
      {==}
    case W.Jump{d,old,st}: odd({W.Trap{} == shut(r,ls) : W.Flow},xs,r,ok)
    case W.Exited{x,st}: odd({W.Run{ls,W.Push{x,W.EmptyStack{}},st} == shut(r,ls) : W.Flow},xs,r,ok)
