import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeReturn.bend as R
import ./SizeClass.bend as D

# A completed branch must restore its stack. At an exit in the
# size-class routine the only live locals are the receiver, key and
# accumulated class. All other slots may differ on the two paths.
type View is Data:
  BadSize{}
  SizeStop{}
  LiveSize{record: W.Slot,key: W.Slot,level: W.Slot,state: W.State}

def live(+ls: W.Locals,st: W.State) -> View:
  LiveSize{W.get(ls,0n),W.get(ls,1n),W.get(ls,3n),st}

def look(f: W.Flow) -> View:
  match f:
    case W.Fork{b,x,y}: Bool.pick(View,b,look(x),look(y))
    case W.Run{ls,W.EmptyStack{},st}: live(ls,st)
    case W.Trap{}: SizeStop{}
    case _: BadSize{}

def frame(f: W.Flow) -> W.Locals:
  match f:
    case W.Run{ls,_,_}: ls
    case _: W.BaseLocals{}

def Holds(v: View,+f: W.Flow) -> Type:
  match v:
    case BadSize{}: Unit
    case SizeStop{}: {f == W.Trap{} : W.Flow}
    case LiveSize{p,i,x,st}:
      {f == W.Run{frame(f),W.EmptyStack{},st} : W.Flow} &
      {W.get(frame(f),0n) == p : W.Slot} &
      {W.get(frame(f),1n) == i : W.Slot} &
      {W.get(frame(f),3n) == x : W.Slot}

def exact(+f: W.Flow) -> Holds(look(f),F.path(f)):
  match f:
    case W.Fork{True{},l,r}: exact(l)
    case W.Fork{False{},l,r}: exact(r)
    case W.Run{ls,W.EmptyStack{},st}: ({==},{==},{==},{==})
    case W.Run{ls,W.Push{_,_},st}: Unit{}
    case W.Trap{}: {==}
    case W.Jump{d,ls,st}: Unit{}
    case W.Exited{v,st}: Unit{}

def evidence(+f: W.Flow,+v: View,ok: {look(f) == v : View}) -> Holds(v,F.path(f)):
  %ok : Holds(_,F.path(f))
  exact(f)

def goal(p: W.Slot,i: Nat,r: D.Reply) -> View:
  match r:
    case D.Failed{}: SizeStop{}
    case D.Sized{c,ys}: LiveSize{p,W.Long{i},W.Long{D.size(c)},R.state(ys)}

def path(+f: W.Flow) -> {look(f) == look(F.path(f)) : View}:
  match f:
    case W.Fork{True{},l,r}: path(l)
    case W.Fork{False{},l,r}: path(r)
    case W.Run{ls,W.EmptyStack{},st}: {==}
    case W.Run{ls,W.Push{_,_},st}: {==}
    case W.Trap{}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}

def use(+f: W.Flow,+g: W.Flow,+v: View,ok: {F.path(f) == F.path(g) : W.Flow},end: {look(g) == v : View}) ->
  {look(f) == v : View}:
  %Equal.sym(View,look(f),look(F.path(f)),path(f)) : {_ == v : View}
  %Equal.sym(W.Flow,F.path(f),F.path(g),ok) : {look(_) == v : View}
  %path(g) : {_ == v : View}
  end
