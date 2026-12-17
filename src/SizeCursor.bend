import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeDispatch.bend as G
import ./Signed.bend as Z

# A loop header carries local 4 in addition to the three slots that
# must remain live when the class computation finishes.
type Head is Data:
  InvalidHead{}
  NoHead{}
  EnterSize{record: W.Slot,key: W.Slot,next: W.Slot,level: W.Slot,store: W.State}

def live(+ls: W.Locals,st: W.State) -> Head:
  EnterSize{W.get(ls,0n),W.get(ls,1n),W.get(ls,4n),W.get(ls,3n),st}

def look(f: W.Flow) -> Head:
  match f:
    case W.Fork{b,x,y}: Bool.pick(Head,b,look(x),look(y))
    case W.Run{ls,W.EmptyStack{},st}: live(ls,st)
    case W.Trap{}: NoHead{}
    case _: InvalidHead{}

def at(j: D.Cursor) -> W.Slot:
  match j:
    case D.NoFields{}: W.Limit{True{},0n}
    case D.At{n}: W.Long{n}
    case D.Outside{}: W.Unknown{}

def goal(p: W.Slot,i: W.Slot,ys: List<&2,List<&2,Nat>>,j: D.Cursor,c: D.Class) -> Head:
  match j:
    case D.Outside{}: NoHead{}
    case D.NoFields{}: EnterSize{p,i,W.Limit{True{},0n},W.Long{D.size(c)},R.state(ys)}
    case D.At{n}: EnterSize{p,i,W.Long{n},W.Long{D.size(c)},R.state(ys)}

def Holds(v: Head,+f: W.Flow) -> Type:
  match v:
    case InvalidHead{}: Unit
    case NoHead{}: {f == W.Trap{} : W.Flow}
    case EnterSize{p,i,j,x,st}:
      {f == W.Run{L.frame(f),W.EmptyStack{},st} : W.Flow} &
      {W.get(L.frame(f),0n) == p : W.Slot} &
      {W.get(L.frame(f),1n) == i : W.Slot} &
      {W.get(L.frame(f),4n) == j : W.Slot} &
      {W.get(L.frame(f),3n) == x : W.Slot}

def exact(+f: W.Flow) -> Holds(look(f),F.path(f)):
  match f:
    case W.Fork{True{},l,r}: exact(l)
    case W.Fork{False{},l,r}: exact(r)
    case W.Run{ls,W.EmptyStack{},st}: ({==},{==},{==},{==},{==})
    case W.Run{ls,W.Push{_,_},st}: Unit{}
    case W.Trap{}: {==}
    case W.Jump{d,ls,st}: Unit{}
    case W.Exited{v,st}: Unit{}

def evidence(+f: W.Flow,+v: Head,ok: {look(f) == v : Head}) -> Holds(v,F.path(f)):
  %ok : Holds(_,F.path(f))
  exact(f)

def start() -> W.Code:
  A.take(2n,A.after(3n,C.fields()),W.End{})

def init(a: R.ABI,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,ls: W.Locals,m: Nat) -> W.Flow:
  W.exec(start(),R.start(G.layout(R.owner(a,xs),i,ls),ys),m)

def seed(b: Bool,p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  +frame = G.layout(p,i,ls)
  Bool.pick(W.Locals,b,W.SetAt{3n,W.Long{1n},frame},frame)

def begin(a: R.ABI,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,ls: W.Locals,m: Nat,b: Bool,p: W.Slot) -> Head:
  +base = seed(b,R.owner(a,xs),i,ls)
  +t = A.after(15n,A.block(4n,C.fields()))
  look(W.leave(W.exec(t,W.push(p,base,W.EmptyStack{},R.state(ys)),m)))

def choice(struc: Bool,enum: Bool,sign: Cmp,+skip: Head,read: Head) -> Head:
  +next = Bool.pick(Head,Cmp.is_lt(sign),skip,read)
  Bool.pick(Head,struc,next,Bool.pick(Head,Bool.not(enum),skip,next))

def stage(+struc: Bool,+enum: Bool,+sign: Cmp,+p: W.Slot,+i: W.Slot,+ys: List<&2,List<&2,Nat>>,
          zero: Head,one: Head) -> Head:
  Bool.pick(Head,Bool.not(enum),
    choice(struc,enum,sign,goal(p,i,ys,D.NoFields{},D.Class0{}),zero),
    choice(struc,enum,sign,goal(p,i,ys,D.NoFields{},D.Class1{}),one))

def probe(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,
          +m: Nat,+p: W.Slot,+idx: W.Slot) -> Head:
  +row = S.row_at(ys,i)
  +kind = S.cell(row,0n)
  stage(Nat.is_eq(kind,8n),Nat.is_eq(kind,9n),Z.compare(S.cell(row,3n),0n),p,idx,ys,
    begin(a,xs,ys,i,ls,m,False{},p),begin(a,xs,ys,i,ls,m,True{},p))

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) ->
  {look(init(a,xs,ys,i,ls,m)) == probe(a,xs,ys,i,ls,m,W.get(ls,0n),W.get(ls,1n)) : Head}:
  {==}

def seen(order: Cmp,next: Head) -> Head:
  +order = order
  Bool.pick(Head,Cmp.is_ge(order),NoHead{},Bool.pick(Head,Cmp.is_lt(order),next,NoHead{}))

def head(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,c: D.Class) -> Head:
  +d = S.cell(S.row_at(ys,i),3n)
  seen(Nat.cmp(d,S.rows(xs)),goal(W.get(ls,0n),W.get(ls,1n),ys,D.At{D.wide(S.row_at(xs,d),4n)},c))

def address(+b: Bool,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,m: Nat) ->
  {begin(a,xs,ys,i,ls,m,b,R.owner(a,xs)) ==
    head(xs,ys,i,ls,Bool.pick(D.Class,b,D.Class1{},D.Class0{})) : Head}:
  match b:
    case True{}: {==}
    case False{}: {==}

def entered(+struc: Bool,+enum: Bool,+sign: Cmp,+bound: Cmp,+first: Nat,+ys: List<&2,List<&2,Nat>>,
            +p: W.Slot,+i: W.Slot) ->
  {stage(struc,enum,sign,p,i,ys,
         seen(bound,goal(p,i,ys,D.At{first},D.Class0{})),seen(bound,goal(p,i,ys,D.At{first},D.Class1{}))) ==
   goal(p,i,ys,Bool.pick(D.Cursor,Bool.and(Bool.or(struc,enum),Cmp.is_ge(sign)),
     Bool.pick(D.Cursor,Cmp.is_lt(bound),D.At{first},D.Outside{}),D.NoFields{}),
     Bool.pick(D.Class,enum,D.Class1{},D.Class0{})) : Head}:
  match struc enum sign bound:
    case False{} False{} _ _: {==}
    case True{} False{} LT{} _: {==}
    case True{} False{} GT{} LT{}: {==}
    case True{} False{} EQ{} LT{}: {==}
    case True{} False{} GT{} EQ{}: {==}
    case True{} False{} EQ{} EQ{}: {==}
    case True{} False{} GT{} GT{}: {==}
    case True{} False{} EQ{} GT{}: {==}
    case False{} True{} LT{} _: {==}
    case False{} True{} GT{} LT{}: {==}
    case False{} True{} EQ{} LT{}: {==}
    case False{} True{} GT{} EQ{}: {==}
    case False{} True{} EQ{} EQ{}: {==}
    case False{} True{} GT{} GT{}: {==}
    case False{} True{} EQ{} GT{}: {==}
    case True{} True{} LT{} _: {==}
    case True{} True{} GT{} LT{}: {==}
    case True{} True{} EQ{} LT{}: {==}
    case True{} True{} GT{} EQ{}: {==}
    case True{} True{} EQ{} EQ{}: {==}
    case True{} True{} GT{} GT{}: {==}
    case True{} True{} EQ{} GT{}: {==}

def first(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> D.Cursor:
  +row = S.row_at(ys,i)
  D.first(xs,S.cell(row,0n),S.cell(row,3n))

def level(ys: List<&2,List<&2,Nat>>,i: Nat) -> D.Class:
  Bool.pick(D.Class,Nat.is_eq(S.cell(S.row_at(ys,i),0n),9n),D.Class1{},D.Class0{})

def read(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,
         +m: Nat,+b: Bool,+c: D.Class,rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
         eq: {Bool.pick(D.Class,b,D.Class1{},D.Class0{}) == c : D.Class}) ->
  {begin(a,xs,ys,i,ls,m,b,W.get(ls,0n)) == head(xs,ys,i,ls,c) : Head}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),rec) :
    {begin(a,xs,ys,i,ls,m,b,_) == head(xs,ys,i,ls,c) : Head}
  %eq : {begin(a,xs,ys,i,ls,m,b,R.owner(a,xs)) == head(xs,ys,i,ls,_) : Head}
  address(b,a,xs,ys,i,ls,m)

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
             +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot}) ->
  {look(init(a,xs,ys,i,ls,m)) == goal(R.owner(a,xs),W.Long{i},ys,first(xs,ys,i),level(ys,i)) : Head}:
  +p = W.get(ls,0n)
  +id = W.get(ls,1n)
  +r = S.row_at(ys,i)
  +k = S.cell(r,0n)
  +d = S.cell(r,3n)
  +t = Nat.is_eq(k,8n)
  +e = Nat.is_eq(k,9n)
  +s = Z.compare(d,0n)
  +lhs = look(init(a,xs,ys,i,ls,m))
  +rhs = goal(p,id,ys,first(xs,ys,i),level(ys,i))
  +zero = begin(a,xs,ys,i,ls,m,False{},p)
  +one = begin(a,xs,ys,i,ls,m,True{},p)
  +x = head(xs,ys,i,ls,D.Class0{})
  +y = head(xs,ys,i,ls,D.Class1{})
  %rec : {lhs == goal(_,W.Long{i},ys,first(xs,ys,i),level(ys,i)) : Head}
  %key : {lhs == goal(p,_,ys,first(xs,ys,i),level(ys,i)) : Head}
  %Equal.sym(Head,lhs,probe(a,xs,ys,i,ls,m,p,id),execute(a,xs,ys,i,ls,m)) : {_ == rhs : Head}
  %Equal.sym(Head,zero,x,read(a,xs,ys,i,ls,m,False{},D.Class0{},rec,{==})) :
    {stage(t,e,s,p,id,ys,_,one) == rhs : Head}
  %Equal.sym(Head,one,y,read(a,xs,ys,i,ls,m,True{},D.Class1{},rec,{==})) :
    {stage(t,e,s,p,id,ys,x,_) == rhs : Head}
  entered(t,e,s,Nat.cmp(d,S.rows(xs)),D.wide(S.row_at(xs,d),4n),ys,p,id)
