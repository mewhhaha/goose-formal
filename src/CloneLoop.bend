import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CloneCode.bend as C
import ./CloneProbe.bend as K
import ./CloneRule.bend as Z
import ./ImageTypeRule.bend as X
import ./SizeClass.bend as H
import ./SizeReturn.bend as R
import ./SelectedFlow.bend as F

# Track the result bit as well as owner, key and depth until publication.
type View is Data:
  BadLoop{}
  LoopTrap{}
  LiveLoop{record: W.Slot,key: W.Slot,depth: W.Slot,flag: W.Slot,state: W.State}

def live(+ls: W.Locals,st: W.State) -> View:
  LiveLoop{W.get(ls,0n),W.get(ls,1n),W.get(ls,2n),W.get(ls,6n),st}

def look(f: W.Flow) -> View:
  match f:
    case W.Fork{b,x,y}: Bool.pick(View,b,look(x),look(y))
    case W.Run{ls,W.EmptyStack{},st}: live(ls,st)
    case W.Trap{}: LoopTrap{}
    case _: BadLoop{}

def frame(f: W.Flow) -> W.Locals:
  match f:
    case W.Run{ls,_,_}: ls
    case _: W.BaseLocals{}

def Holds(v: View,+f: W.Flow) -> Type:
  match v:
    case BadLoop{}: Unit
    case LoopTrap{}: {f == W.Trap{} : W.Flow}
    case LiveLoop{p,i,d,x,st}:
      {f == W.Run{frame(f),W.EmptyStack{},st} : W.Flow} &
      {W.get(frame(f),0n) == p : W.Slot} &
      {W.get(frame(f),1n) == i : W.Slot} &
      {W.get(frame(f),2n) == d : W.Slot} &
      {W.get(frame(f),6n) == x : W.Slot}

def exact(+f: W.Flow) -> Holds(look(f),F.path(f)):
  match f:
    case W.Fork{True{},l,r}: exact(l)
    case W.Fork{False{},l,r}: exact(r)
    case W.Run{ls,W.EmptyStack{},st}: ({==},{==},{==},{==},{==})
    case W.Run{ls,W.Push{_,_},st}: Unit{}
    case W.Trap{}: {==}
    case W.Jump{d,ls,st}: Unit{}
    case W.Exited{v,st}: Unit{}

def evidence(+f: W.Flow,+v: View,ok: {look(f) == v : View}) -> Holds(v,F.path(f)):
  %ok : Holds(_,F.path(f))
  exact(f)

def goal(p: W.Slot,i: Nat,d: Nat,r: X.Reply) -> View:
  match r:
    case X.Failed{}: LoopTrap{}
    case X.Flagged{b,ys}: LiveLoop{p,W.Long{i},W.Long{d},W.Flag{b},R.state(ys)}

def path(+f: W.Flow) -> {look(f) == look(F.path(f)) : View}:
  match f:
    case W.Fork{True{},l,r}: path(l)
    case W.Fork{False{},l,r}: path(r)
    case W.Run{ls,stack,st}: {==}
    case W.Trap{}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}

def use(+f: W.Flow,+g: W.Flow,+v: View,ok: {F.path(f) == F.path(g) : W.Flow},end: {look(g) == v : View}) ->
  {look(f) == v : View}:
  %Equal.sym(View,look(f),look(F.path(f)),path(f)) : {_ == v : View}
  %Equal.sym(W.Flow,F.path(f),F.path(g),ok) : {look(_) == v : View}
  %path(g) : {_ == v : View}
  end

def code(s: S.Schedule,mode: Nat,a: R.ABI,xs: List<&2,List<&2,Nat>>) -> W.Code:
  C.code(s,mode,C.image(1n+S.rows(R.initial(a)),1n+S.rows(xs)))

def end(r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{b,ys}: W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},R.state(ys)}

def Query(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+d: Nat -> @+ls: W.Locals ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(code(s,1n,a,xs),R.start(K.params(False{},R.owner(a,xs),i,d,ls),ys),m)) ==
    end(Z.run(s,S.Modulo{m},1n,xs,ys,H.At{i},d)) : W.Flow}

# Fields and variants have i32 cursors. A tuple's first link is i64 and
# its subsequent i32 links are sign-extended into the same i64 local.
type Scan is Data:
  Fields{}
  Variants{}
  Items{}

def mode(k: Scan) -> Nat:
  match k:
    case Fields{}: 0n
    case Variants{}: 1n
    case Items{}: 2n

def index(k: Scan) -> Nat:
  match k:
    case Items{}: 12n
    case _: 5n

def alias(k: Scan) -> Nat:
  match k:
    case Items{}: 4n
    case _: 7n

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

def result(s: S.Schedule,+k: Scan,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,d: Nat,m: Nat) -> X.Reply:
  Z.run(s,S.Modulo{m},mode(k),xs,ys,H.At{wide(k,j)},d)

def loop(op: W.Code) -> W.Code:
  W.Block{W.Block{op,W.End{}},W.End{}}

def Loops(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+k: Scan -> @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+d: Nat -> @+j: Nat -> @+ls: W.Locals ->
  @rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} ->
  @key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @depth: {W.get(ls,2n) == W.Long{d} : W.Slot} ->
  @zero: {W.get(ls,6n) == W.Flag{False{}} : W.Slot} ->
  @saved: {W.get(ls,alias(k)) == W.Flag{False{}} : W.Slot} ->
  @cursor: {W.get(ls,index(k)) == slot(k,j) : W.Slot} ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {look(W.exec(loop(code(s,mode(k),a,xs)),R.start(ls,ys),m)) ==
    goal(R.owner(a,xs),i,d,result(s,k,xs,ys,j,d,m)) : View}

def Children(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  Query(Z.sub(s),a,xs,m) & Loops(s,a,xs,m)
