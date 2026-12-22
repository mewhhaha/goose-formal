import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionCode.bend as C
import ./RegionRule.bend as D
import ./RegionCache.bend as E
import ./SizeClass.bend as H
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./SizeProbe.bend as K
import ./SizeCursor.bend as B
import ./SelectedFlow.bend as F

# A struct and an enum keep an i32 cursor. The tuple starts at a full
# i64 index and sign-extends every next link before the following test.
type Scan is Data:
  Fields{}
  Items{}
  Variants{}

def mode(k: Scan) -> Nat:
  match k:
    case Fields{}: 0n
    case Items{}: 1n
    case Variants{}: 2n

def index(k: Scan) -> Nat:
  match k:
    case Fields{}: 8n
    case Items{}: 4n
    case Variants{}: 7n

def wide(k: Scan,j: Nat) -> Nat:
  match k:
    case Items{}: j
    case _: S.link(True{},j)

def slot(k: Scan,j: Nat) -> W.Slot:
  match k:
    case Items{}: W.Long{j}
    case _: W.Full32{j}

def link(k: Scan,j: Nat) -> Nat:
  match k:
    case Items{}: S.link(True{},j)
    case _: j

def extend(+k: Scan,+j: Nat) -> {wide(k,link(k,j)) == S.link(True{},j) : Nat}:
  match k:
    case Fields{}: {==}
    case Items{}: {==}
    case Variants{}: {==}

def code(s: S.Schedule,mode: Nat,a: R.ABI,xs: List<&2,List<&2,Nat>>) -> W.Code:
  C.code(s,mode,C.image(1n+S.rows(R.initial(a)),1n+S.rows(xs)))

def end(r: E.Reply) -> W.Flow:
  match r:
    case E.Failed{}: W.Trap{}
    case E.Width{w,ys}: W.Run{W.BaseLocals{},R.value(w),R.state(ys)}

def goal(p: W.Slot,i: Nat,r: E.Reply) -> L.View:
  match r:
    case E.Failed{}: L.SizeStop{}
    case E.Width{w,ys}: L.LiveSize{p,W.Long{i},W.Long{w},R.state(ys)}

def Query(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+top: Bool -> @+ls: W.Locals ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(code(s,1n,a,xs),R.start(K.params(top,R.owner(a,xs),i,ls),ys),m)) ==
    end(D.run(s,S.Modulo{m},1n,xs,ys,H.At{i},0n)) : W.Flow}

def live(k: Scan,+ls: W.Locals,st: W.State) -> B.Head:
  B.EnterSize{W.get(ls,0n),W.get(ls,1n),W.get(ls,index(k)),W.get(ls,3n),st}

def look(+k: Scan,f: W.Flow) -> B.Head:
  match f:
    case W.Fork{b,x,y}: Bool.pick(B.Head,b,look(k,x),look(k,y))
    case W.Run{ls,W.EmptyStack{},st}: live(k,ls,st)
    case W.Trap{}: B.NoHead{}
    case _: B.InvalidHead{}

def Holds(+k: Scan,v: B.Head,+f: W.Flow) -> Type:
  match v:
    case B.InvalidHead{}: Unit
    case B.NoHead{}: {f == W.Trap{} : W.Flow}
    case B.EnterSize{p,i,j,x,st}:
      {f == W.Run{L.frame(f),W.EmptyStack{},st} : W.Flow} &
      {W.get(L.frame(f),0n) == p : W.Slot} &
      {W.get(L.frame(f),1n) == i : W.Slot} &
      {W.get(L.frame(f),index(k)) == j : W.Slot} &
      {W.get(L.frame(f),3n) == x : W.Slot}

def exact(+k: Scan,+f: W.Flow) -> Holds(k,look(k,f),F.path(f)):
  match f:
    case W.Fork{True{},l,r}: exact(k,l)
    case W.Fork{False{},l,r}: exact(k,r)
    case W.Run{ls,W.EmptyStack{},st}: ({==},{==},{==},{==},{==})
    case W.Run{ls,W.Push{_,_},st}: Unit{}
    case W.Trap{}: {==}
    case W.Jump{d,ls,st}: Unit{}
    case W.Exited{v,st}: Unit{}

def evidence(+k: Scan,+f: W.Flow,+v: B.Head,ok: {look(k,f) == v : B.Head}) -> Holds(k,v,F.path(f)):
  %ok : Holds(k,_,F.path(f))
  exact(k,f)

def path(+k: Scan,+f: W.Flow) -> {look(k,f) == look(k,F.path(f)) : B.Head}:
  match f:
    case W.Fork{True{},l,r}: path(k,l)
    case W.Fork{False{},l,r}: path(k,r)
    case W.Run{ls,stack,st}: {==}
    case W.Trap{}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}

def use(+k: Scan,+f: W.Flow,+g: W.Flow,+v: B.Head,ok: {F.path(f) == F.path(g) : W.Flow},
        done: {look(k,g) == v : B.Head}) -> {look(k,f) == v : B.Head}:
  %Equal.sym(B.Head,look(k,f),look(k,F.path(f)),path(k,f)) : {_ == v : B.Head}
  %Equal.sym(W.Flow,F.path(f),F.path(g),ok) : {look(k,_) == v : B.Head}
  %path(k,g) : {_ == v : B.Head}
  done

def entry(k: Scan,p: W.Slot,i: Nat,j: Nat,x: Nat,ys: List<&2,List<&2,Nat>>) -> B.Head:
  B.EnterSize{p,W.Long{i},slot(k,j),W.Long{x},R.state(ys)}

def result(+s: S.Schedule,+k: Scan,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+acc: Nat,+m: Nat) -> E.Reply:
  D.run(s,S.Modulo{m},mode(k),xs,ys,H.At{wide(k,j)},acc)

def loop(op: W.Code) -> W.Code:
  W.Block{W.Block{op,W.End{}},W.End{}}

def Loops(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+k: Scan -> @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+j: Nat -> @+acc: Nat -> @+f: W.Flow ->
  @ok: {look(k,f) == entry(k,R.owner(a,xs),i,j,acc,ys) : B.Head} ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {L.look(W.exec(loop(code(s,mode(k),a,xs)),f,m)) ==
    goal(R.owner(a,xs),i,result(s,k,xs,ys,j,acc,m)) : L.View}
