import Base
import ./Bounds.bend as T
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./CodeSplit.bend as A
import ./CloneCode.bend as C
import ./CloneRule.bend as Q
import ./CloneProbe.bend as K
import ./ImageTypeRule.bend as X
import ./SizeReturn.bend as R
import ./SizeLoad.bend as Y
import ./SelectedFlow.bend as F

# The optimized owner test inlines cc_kind, including both of its
# signed checks. A non-owner must keep the array address in local 4.
type View is Data:
  ArrayStopped{}
  ArrayInvalid{}
  ArrayExit{p: W.Slot,i: W.Slot,d: W.Slot,v: W.Slot,st: W.State}
  ArrayElement{p: W.Slot,i: W.Slot,d: W.Slot,row: W.Slot,st: W.State}

def view(f: W.Flow) -> View:
  match f:
    case W.Fork{b,x,y}: Bool.pick(View,b,view(x),view(y))
    case W.Run{+ls,W.EmptyStack{},st}: ArrayElement{W.get(ls,0n),W.get(ls,1n),W.get(ls,2n),W.get(ls,4n),st}
    case W.Jump{0n,+ls,st}: ArrayExit{W.get(ls,0n),W.get(ls,1n),W.get(ls,2n),W.get(ls,6n),st}
    case W.Trap{}: ArrayStopped{}
    case _: ArrayInvalid{}

def Holds(r: View,+f: W.Flow) -> Type:
  match r:
    case ArrayInvalid{}: Unit
    case ArrayStopped{}: {f == W.Trap{} : W.Flow}
    case ArrayExit{p,i,d,v,st}:
      {f == W.Jump{0n,K.frame(f),st} : W.Flow} &
      {W.get(K.frame(f),0n) == p : W.Slot} & {W.get(K.frame(f),1n) == i : W.Slot} &
      {W.get(K.frame(f),2n) == d : W.Slot} & {W.get(K.frame(f),6n) == v : W.Slot}
    case ArrayElement{p,i,d,row,st}:
      {f == W.Run{K.frame(f),W.EmptyStack{},st} : W.Flow} &
      {W.get(K.frame(f),0n) == p : W.Slot} & {W.get(K.frame(f),1n) == i : W.Slot} &
      {W.get(K.frame(f),2n) == d : W.Slot} & {W.get(K.frame(f),4n) == row : W.Slot}

def exact(+f: W.Flow) -> Holds(view(f),F.path(f)):
  match f:
    case W.Fork{True{},l,r}: exact(l)
    case W.Fork{False{},l,r}: exact(r)
    case W.Jump{0n,ls,st}: ({==},{==},{==},{==},{==})
    case W.Jump{1n+_,_,_}: Unit{}
    case W.Trap{}: {==}
    case W.Run{_,W.EmptyStack{},_}: ({==},{==},{==},{==},{==})
    case W.Run{_,W.Push{_,_},_}: Unit{}
    case W.Exited{_,_}: Unit{}

def evidence(+f: W.Flow,+v: View,ok: {view(f) == v : View}) -> Holds(v,F.path(f)):
  %ok : Holds(_,F.path(f))
  exact(f)

def code() -> W.Code:
  A.body(A.block(11n,A.body(C.dispatch())))

def run(ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  W.leave(W.exec(code(),R.start(ls,ys),m))

def post(c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat,v: W.Slot) -> W.Flow:
  W.leave(Y.load(c,ls,ys,v,m))

def read(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,+ls: W.Locals,+i: Nat,
         rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {run(ls,ys,m) == post(A.after(3n,code()),W.SetAt{7n,R.owner(a,xs),ls},ys,m,W.Long{i}) : W.Flow}:
  +p = R.owner(a,xs)
  +goal = post(A.after(3n,code()),W.SetAt{7n,p,ls},ys,m,W.Long{i})
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) : {post(A.after(1n,code()),ls,ys,m,_) == goal : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) : {post(A.after(3n,code()),W.SetAt{7n,p,ls},ys,m,_) == goal : W.Flow}
  {==}

def trial(+neg: Bool,+large: Bool,+order: Cmp,other: Bool,grow: Bool,shrink: Bool,+yes: View,+no: View) -> View:
  +stop : View = ArrayStopped{}
  +ok = Cmp.is_lt(order)
  +picked = Bool.pick(View,grow,Bool.pick(View,Bool.not(True{}),no,yes),Bool.pick(View,Bool.not(shrink),no,yes))
  +go = Bool.pick(View,Cmp.is_ge(order),stop,Bool.pick(View,ok,picked,stop))
  +inside = Bool.pick(View,ok,Bool.pick(View,Bool.not(other),go,no),stop)
  Bool.pick(View,neg,no,Bool.pick(View,Bool.not(large),inside,no))

def yes(+ls: W.Locals,st: W.State) -> View:
  ArrayExit{W.get(ls,0n),W.get(ls,1n),W.get(ls,2n),W.Flag{True{}},st}

def no(+ls: W.Locals,st: W.State) -> View:
  ArrayElement{W.get(ls,0n),W.get(ls,1n),W.get(ls,2n),W.get(ls,4n),st}

def actual(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,+ls: W.Locals,+i: Nat) ->
  {view(post(A.after(3n,code()),W.SetAt{7n,R.owner(a,xs),ls},ys,m,W.Long{i})) ==
    trial(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),Nat.cmp(i,S.rows(R.initial(a))),
      Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n),Nat.is_eq(S.cell(S.row_at(ys,i),9n),3n),
      Nat.is_eq(S.cell(S.row_at(ys,i),9n),4n),yes(ls,R.state(ys)),no(ls,R.state(ys))) : View}:
  {==}

def agree(+neg: Bool,+large: Bool,+order: Cmp,+grow: Bool,+shrink: Bool,+win: View,+rest: View,
          range: T.Truth(Bool.not(Bool.or(neg,large))),inside: T.Truth(Cmp.is_lt(order))) ->
  {trial(neg,large,order,False{},grow,shrink,win,rest) == Bool.pick(View,Bool.or(grow,shrink),win,rest) : View}:
  match neg large order grow shrink:
    case True{} _ _ _ _: match range:
    case False{} True{} _ _ _: match range:
    case False{} False{} EQ{} _ _: match inside:
    case False{} False{} GT{} _ _: match inside:
    case False{} False{} LT{} True{} _: {==}
    case False{} False{} LT{} False{} True{}: {==}
    case False{} False{} LT{} False{} False{}: {==}

def check(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+m: Nat,+ls: W.Locals,+i: Nat,
          rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
          array: {Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n) == False{} : Bool},
          valid: {X.outside(i,ys) == False{} : Bool}) ->
  {view(run(ls,ys,m)) == Bool.pick(View,Q.owner(S.cell(S.row_at(ys,i),9n)),
    yes(ls,R.state(ys)),no(ls,R.state(ys))) : View}:
  +f = post(A.after(3n,code()),W.SetAt{7n,R.owner(a,xs),ls},ys,m,W.Long{i})
  +n = S.rows(R.initial(a))
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +large = Cmp.is_ge(Z.compare(i,n))
  +order = Nat.cmp(i,n)
  +k = Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n)
  +mode = S.cell(S.row_at(ys,i),9n)
  +grow = Nat.is_eq(mode,3n)
  +shrink = Nat.is_eq(mode,4n)
  +won = yes(ls,R.state(ys))
  +lost = no(ls,R.state(ys))
  +out = Bool.pick(View,Q.owner(mode),won,lost)
  %Equal.sym(W.Flow,run(ls,ys,m),f,read(a,xs,ys,m,ls,i,rec,key)) : {view(_) == out : View}
  %Equal.sym(View,view(f),trial(neg,large,order,k,grow,shrink,won,lost),actual(a,xs,ys,m,ls,i)) : {_ == out : View}
  %Equal.sym(Bool,k,False{},array) : {trial(neg,large,order,_,grow,shrink,won,lost) == out : View}
  agree(neg,large,order,grow,shrink,won,lost,
    %length : T.Truth(Bool.not(Bool.or(neg,Cmp.is_ge(Z.compare(i,_)))))
    %Equal.sym(Bool,X.outside(i,ys),False{},valid) : T.Truth(Bool.not(_))
    Unit{},
    %Equal.sym(Bool,Nat.is_lt(i,n),True{},inside) : T.Truth(_)
    Unit{})
