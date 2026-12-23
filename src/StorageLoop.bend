import Base
import ./ImageTypeRule.bend as X
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageCode.bend as C
import ./StorageRule.bend as Q
import ./Wasm.bend as W

# Track the owner, the key and the result bit until publication. All
# other locals are private to one branch.
type View is Data:
  BadLoop{}
  LoopTrap{}
  LiveLoop{record: W.Slot,key: W.Slot,flag: W.Slot,state: W.State}

def live(+ls: W.Locals,st: W.State) -> View:
  LiveLoop{W.get(ls,0n),W.get(ls,1n),W.get(ls,5n),st}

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
    case LiveLoop{p,i,x,st}:
      {f == W.Run{frame(f),W.EmptyStack{},st} : W.Flow} &
      {W.get(frame(f),0n) == p : W.Slot} &
      {W.get(frame(f),1n) == i : W.Slot} &
      {W.get(frame(f),5n) == x : W.Slot}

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

def goal(p: W.Slot,i: Nat,r: X.Reply) -> View:
  match r:
    case X.Failed{}: LoopTrap{}
    case X.Flagged{b,ys}: LiveLoop{p,W.Long{i},W.Flag{b},R.state(ys)}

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

def exit(+ls: W.Locals,+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+b: Bool,
         rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         flag: {W.get(ls,5n) == W.Flag{b} : W.Slot}) ->
  {live(ls,R.state(ys)) == goal(p,i,X.Flagged{b,ys}) : View}:
  +st = R.state(ys)
  %rec : {live(ls,st) == LiveLoop{_,W.Long{i},W.Flag{b},st} : View}
  %key : {live(ls,st) == LiveLoop{W.get(ls,0n),_,W.Flag{b},st} : View}
  %flag : {live(ls,st) == LiveLoop{W.get(ls,0n),W.get(ls,1n),_,st} : View}
  {==}

def end(r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{b,ys}: W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},R.state(ys)}

def params(p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{0n,p,W.SetAt{1n,W.Long{i},ls}}

def Query(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+ls: W.Locals ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(C.code(s),R.start(params(R.owner(a,xs),i,ls),ys),m)) ==
    end(Q.run(s,S.Modulo{m},xs,ys,D.At{i})) : W.Flow}

def loop(op: W.Code) -> W.Code:
  W.Block{W.Block{op,W.End{}},W.End{}}

# Local 3 holds the saved alias state, which is never set here. The
# result local starts true and only a failing child clears it.
def Loops(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+j: Nat -> @+ls: W.Locals ->
  @rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} ->
  @key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @flag: {W.get(ls,5n) == W.Flag{True{}} : W.Slot} ->
  @saved: {W.get(ls,3n) == W.Flag{False{}} : W.Slot} ->
  @cursor: {W.get(ls,10n) == W.Long{j} : W.Slot} ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {look(W.exec(loop(C.code(s)),R.start(ls,ys),m)) ==
    goal(R.owner(a,xs),i,Q.run(s,S.Modulo{m},xs,ys,D.At{j})) : View}

def child(s: S.Schedule) -> S.Schedule:
  match s:
    case S.Visit{head,_}: head
    case _: S.Exhausted{}
