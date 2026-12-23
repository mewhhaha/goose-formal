import Base
import ./ImageTypeRule.bend as X
import ./RelativeBranch.bend as B
import ./RelativeCode.bend as C
import ./RelativeProbe.bend as K
import ./RelativeRule.bend as Q
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./StorageSlot.bend as L
import ./Wasm.bend as W

# Track what the memo write reads: the owner, the key, the memo shift
# and the result bit. Every other local is private to one branch.
type View is Data:
  BadLoop{}
  LoopTrap{}
  LiveLoop{record: W.Slot,key: W.Slot,shift: W.Slot,flag: W.Slot,state: W.State}

def live(+ls: W.Locals,st: W.State) -> View:
  LiveLoop{W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),W.get(ls,8n),st}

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
    case LiveLoop{p,i,k,x,st}:
      {f == W.Run{frame(f),W.EmptyStack{},st} : W.Flow} &
      {W.get(frame(f),0n) == p : W.Slot} &
      {W.get(frame(f),1n) == i : W.Slot} &
      {W.get(frame(f),7n) == k : W.Slot} &
      {W.get(frame(f),8n) == x : W.Slot}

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

def goal(p: W.Slot,i: Nat,k: Nat,r: X.Reply) -> View:
  match r:
    case X.Failed{}: LoopTrap{}
    case X.Flagged{b,ys}: LiveLoop{p,W.Long{i},W.Small{k},W.Flag{b},R.state(ys)}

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

def exit(+ls: W.Locals,+p: W.Slot,+i: Nat,+k: Nat,+ys: List<&2,List<&2,Nat>>,+b: Bool,
         rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         shift: {W.get(ls,7n) == W.Small{k} : W.Slot},flag: {W.get(ls,8n) == W.Flag{b} : W.Slot}) ->
  {live(ls,R.state(ys)) == goal(p,i,k,X.Flagged{b,ys}) : View}:
  +st = R.state(ys)
  %rec : {live(ls,st) == LiveLoop{_,W.Long{i},W.Small{k},W.Flag{b},st} : View}
  %key : {live(ls,st) == LiveLoop{W.get(ls,0n),_,W.Small{k},W.Flag{b},st} : View}
  %shift : {live(ls,st) == LiveLoop{W.get(ls,0n),W.get(ls,1n),_,W.Flag{b},st} : View}
  %flag : {live(ls,st) == LiveLoop{W.get(ls,0n),W.get(ls,1n),W.get(ls,7n),_,st} : View}
  {==}

def end(r: X.Reply) -> W.Flow:
  match r:
    case X.Failed{}: W.Trap{}
    case X.Flagged{b,ys}: W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},R.state(ys)}

def Query(+s: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+ls: W.Locals ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(C.code(s),R.start(K.params(False{},R.owner(a,xs),i,own,ls),ys),m)) ==
    end(Q.run(s,own,S.Modulo{m},False{},xs,ys,D.At{i})) : W.Flow}

def loop(op: W.Code) -> W.Code:
  W.Block{W.Block{op,W.End{}},W.End{}}

def home(a: R.ABI,xs: List<&2,List<&2,Nat>>,i: Nat) -> W.Slot:
  L.addr(L.table(L.types(R.owner(a,xs))),i)

# The locals that one pass reads. Local 4 is the address of the owning
# type, local 6 the question and local 9 the saved alias state.
def Keep(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+own: Bool,+i: Nat,+k: Nat,+ls: W.Locals) -> Type:
  {W.get(ls,0n) == R.owner(a,xs) : W.Slot} &
  {W.get(ls,1n) == W.Long{i} : W.Slot} &
  {W.get(ls,4n) == home(a,xs,i) : W.Slot} &
  {W.get(ls,6n) == W.Flag{own} : W.Slot} &
  {W.get(ls,7n) == W.Small{k} : W.Slot} &
  {W.get(ls,8n) == W.Flag{False{}} : W.Slot} &
  {W.get(ls,9n) == W.Flag{False{}} : W.Slot}

# The result local starts false and only a child with a link sets it.
def Loops(+s: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+j: Nat -> @+k: Nat -> @+tuple: Bool -> @+ls: W.Locals ->
  @keep: Keep(a,xs,own,i,k,ls) -> @cursor: {W.get(ls,15n) == W.Long{j} : W.Slot} ->
  @same: {B.tupled(ys,i) == tuple : Bool} -> @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {look(W.exec(loop(C.code(s)),R.start(ls,ys),m)) ==
    goal(R.owner(a,xs),i,k,Q.run(s,own,S.Modulo{m},tuple,xs,ys,D.At{j})) : View}
