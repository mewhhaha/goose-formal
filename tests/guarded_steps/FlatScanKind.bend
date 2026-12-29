import Base
import ./FlatScanOuter.bend as O
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./Target.bend as T
import ./CodeJoin.bend as J
import ./FlatScanEntry.bend as E
import ./GuardScanLimit.bend as Q
import ./TailRule.bend as K
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeLoad.bend as L

# The flat caller reads the type before selecting the size query.
# The same load as GuardKind uses local 5 for the header here.
# The proof retains the current rows in the mutable table.
def code() -> W.Code:
  A.take(39n,A.block(15n,A.body(T.code())),W.End{})

def ready(p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = L.header(p)
  W.SetAt{11n,L.table(h),W.SetAt{5n,h,ls}}

def kind(ys: K.Rows(),i: Nat) -> Bool:
  Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n)

def tested(+ys: K.Rows(),ls: W.Locals,i: Nat) -> W.Flow:
  W.push(W.Flag{kind(ys,i)},ls,W.EmptyStack{},R.state(ys))

def read(+p: W.Slot,ls: W.Locals,ys: K.Rows(),v: W.Slot,m: Nat) -> W.Flow:
  stack : W.Stack = W.Push{L.base(L.table(L.header(p))),W.EmptyStack{}}
  W.exec(A.after(26n,code()),W.push(v,ready(p,ls),stack,R.state(ys)),m)

def mid(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+i: Nat) ->
  {F.path(L.load(A.after(18n,code()),ready(R.owner(a,xs),ls),ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_ge(i,S.rows(R.initial(a))),W.Trap{},
     F.path(read(R.owner(a,xs),ls,ys,W.get(ls,1n),m))) : W.Flow}:
  {==}

def post(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+ls: W.Locals,+m: Nat,+i: Nat) ->
  {F.path(read(R.owner(a,xs),ls,ys,W.Long{i},m)) ==
   Bool.pick(W.Flow,Nat.is_lt(i,S.rows(R.initial(a))),tested(ys,ready(R.owner(a,xs),ls),i),W.Trap{}) : W.Flow}:
  {==}

def simulate(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,
             owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
             inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  {F.path(W.exec(code(),R.start(ls,ys),m)) == tested(ys,ready(R.owner(a,xs),ls),i) : W.Flow}:
  +p = R.owner(a,xs)
  +t = ready(p,ls)
  +end = tested(ys,t,i)
  +order = Nat.cmp(i,S.rows(R.initial(a)))
  +f = F.path(L.load(A.after(18n,code()),t,ys,W.Long{i},m))
  +g = F.path(read(p,ls,ys,W.get(ls,1n),m))
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) :
    {F.path(L.load(A.after(1n,code()),ls,ys,_,m)) == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {F.path(L.load(A.after(18n,code()),t,ys,_,m)) == end : W.Flow}
  %Equal.sym(W.Flow,f,Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},g),mid(a,xs,ys,ls,m,i)) :
    {_ == end : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},F.path(read(p,ls,ys,_,m))) == end : W.Flow}
  %Equal.sym(W.Flow,F.path(read(p,ls,ys,W.Long{i},m)),Bool.pick(W.Flow,Cmp.is_lt(order),end,W.Trap{}),post(a,xs,ys,ls,m,i)) :
    {Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},_) == end : W.Flow}
  L.active(order,end,inside)

def decision(c: W.Code) -> W.Code:
  A.block(15n,A.body(c))

def arm(c: W.Code) -> W.Code:
  match c:
    case W.If32{x,_,_}: x
    case _: W.End{}

def size(c: W.Code) -> W.Code:
  arm(A.after(39n,decision(c)))

def fields(c: W.Code) -> W.Code:
  A.after(3n,A.after(39n,decision(c)))

def branch(query: W.Code,scan: W.Code) -> W.Code:
  W.If32{query,W.Step{W.False32{},W.End{}},W.Step{W.Eqz32{},W.Step{W.BrIf{0n},scan}}}

def no() -> W.Code:
  W.Step{W.False32{},W.End{}}

def check() -> W.Code:
  W.Step{W.Eqz32{},W.Step{W.BrIf{0n},W.End{}}}

# Check the chosen arm without reducing its body or the later scan.
def Arms(c: W.Code) -> Type:
  match c:
    case W.If32{_,alt,t}:
      {alt == no() : W.Code} & {A.take(2n,t,W.End{}) == check() : W.Code}
    case _: Empty

def Ready(+c: W.Code) -> Data:
  {c == branch(arm(c),A.after(3n,c)) : W.Code}

def selected_arms(+c: W.Code,same: Arms(c)) -> Ready(c):
  match c:
    case W.If32{+q,+alt,+t}:
      (left,right) = same
      +scan = A.after(2n,t)
      %Equal.sym(W.Code,alt,no(),left) :
        {W.If32{q,_,t} == branch(q,scan) : W.Code}
      %O.restore(2n,t) :
        {W.If32{q,no(),_} == branch(q,scan) : W.Code}
      %Equal.sym(W.Code,A.take(2n,t,W.End{}),check(),right) :
        {W.If32{q,no(),J.emit(J.prefix(_),scan)} == branch(q,scan) : W.Code}
      {==}
    case W.End{}: Empty.absurd(Ready(W.End{}),same)
    case W.Step{op,t}: Empty.absurd(Ready(W.Step{op,t}),same)
    case W.Block{b,t}: Empty.absurd(Ready(W.Block{b,t}),same)
    case W.Loop{b,t}: Empty.absurd(Ready(W.Loop{b,t}),same)
    case W.Call{i,k,b,t}: Empty.absurd(Ready(W.Call{i,k,b,t}),same)
    case W.If64{x,y,t}: Empty.absurd(Ready(W.If64{x,y,t}),same)
    case W.IfElse{x,y,t}: Empty.absurd(Ready(W.IfElse{x,y,t}),same)
    case W.IfVoid{x,t}: Empty.absurd(Ready(W.IfVoid{x,t}),same)

def whole(+c: W.Code,front: {A.take(39n,c,W.End{}) == code() : W.Code},arms: Arms(A.after(39n,c))) ->
  {c == J.emit(J.prefix(code()),branch(arm(A.after(39n,c)),A.after(3n,A.after(39n,c)))) : W.Code}:
  +tail = A.after(39n,c)
  +end = branch(arm(tail),A.after(3n,tail))
  %O.restore(39n,c) : {_ == J.emit(J.prefix(code()),end) : W.Code}
  %Equal.sym(W.Code,A.take(39n,c,W.End{}),code(),front) :
    {J.emit(J.prefix(_),tail) == J.emit(J.prefix(code()),end) : W.Code}
  %Equal.sym(W.Code,tail,end,selected_arms(tail,arms)) :
    {J.emit(J.prefix(code()),_) == J.emit(J.prefix(code()),end) : W.Code}
  {==}

def actual(+xs: K.Rows(),+ys: K.Rows(),+child: W.Code) ->
  {decision(E.link(xs,ys,child)) == J.emit(J.prefix(code()),
    branch(size(E.link(xs,ys,child)),fields(E.link(xs,ys,child)))) : W.Code}:
  whole(decision(E.link(xs,ys,child)),{==},({==},{==}))

def bit(ls: W.Locals,ys: K.Rows(),b: Bool) -> W.Flow:
  W.push(W.Flag{b},ls,W.EmptyStack{},R.state(ys))

def drop(scan: W.Code) -> W.Code:
  W.Step{W.Eqz32{},W.Step{W.BrIf{0n},scan}}

def rejected(+scan: W.Code,+ls: W.Locals,+ys: K.Rows(),+m: Nat,+n: Nat) ->
  {F.path(W.limited(drop(scan),bit(ls,ys,False{}),m,n)) == W.Jump{0n,ls,R.state(ys)} : W.Flow}:
  +j : W.Flow = W.Jump{0n,ls,R.state(ys)}
  +f : W.Flow = W.Fork{True{},j,R.start(ls,ys)}
  %Equal.sym(W.Flow,F.path(W.limited(scan,f,m,n)),F.path(W.limited(scan,j,m,n)),
      F.exec_at(scan,f,m,n,j,{==})) : {_ == j : W.Flow}
  %J.jump_at(scan,m,0n,ls,R.state(ys),n) : {F.path(_) == j : W.Flow}
  {==}

# Join the kind load to either arm. A size query may replace the rows
# while preserving the locals that the final setter reads.
def selected(+body: W.Code,+query: W.Code,+scan: W.Code,+ls: W.Locals,+ys: K.Rows(),+out: W.Flow,
             +m: Nat,+n: Nat,+f: W.Flow,+kind: Bool,
             shape: {body == J.emit(J.prefix(code()),branch(query,scan)) : W.Code},
             test: {F.path(W.limited(code(),f,m,n)) == bit(ls,ys,kind) : W.Flow},
             done: {F.path(W.limited(branch(query,scan),bit(ls,ys,kind),m,n)) == out : W.Flow}) ->
  {F.path(W.limited(body,f,m,n)) == out : W.Flow}:
  +p = J.prefix(code())
  +b = branch(query,scan)
  +v = W.limited(J.emit(p,W.End{}),f,m,n)
  +h = W.limited(code(),f,m,n)
  +end = bit(ls,ys,kind)
  %Equal.sym(W.Code,body,J.emit(p,b),shape) : {F.path(W.limited(_,f,m,n)) == out : W.Flow}
  %Equal.sym(W.Flow,W.limited(J.emit(p,b),f,m,n),W.limited(b,v,m,n),J.compose_at(p,b,f,m,n)) :
    {F.path(_) == out : W.Flow}
  %Equal.sym(W.Code,J.emit(p,W.End{}),code(),{==}) :
    {F.path(W.limited(b,W.limited(_,f,m,n),m,n)) == out : W.Flow}
  Equal.trans(W.Flow,F.path(W.limited(b,h,m,n)),F.path(W.limited(b,end,m,n)),out,
    F.exec_at(b,h,m,n,end,test),done)

def load(+a: R.ABI,+xs: K.Rows(),+ys: K.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+k: Bool,
         owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},same: {kind(ys,i) == k : Bool}) ->
  {F.path(W.limited(code(),R.start(ls,ys),m,n)) == bit(ready(R.owner(a,xs),ls),ys,k) : W.Flow}:
  +t = ready(R.owner(a,xs),ls)
  +f = R.start(ls,ys)
  %Equal.sym(W.Flow,W.limited(code(),f,m,n),W.exec(code(),f,m),Q.same(code(),f,m,n,{==})) :
    {F.path(_) == bit(t,ys,k) : W.Flow}
  %same : {F.path(W.exec(code(),f,m)) == bit(t,ys,_) : W.Flow}
  simulate(a,xs,ys,i,ls,m,owner,key,inside)
