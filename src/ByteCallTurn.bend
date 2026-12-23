import Base
import ./Bits.bend as B
import ./ByteCallCode.bend as C
import ./ByteClass.bend as D
import ./ByteField.bend as H
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./FieldMachine.bend as F
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# The addresses are fixed for the whole call. The header still names
# the type table held at the entry of the outermost caller.
type Site is Data:
  At{record: Nat,links: Nat,nodes: Nat,data: Nat,types: Nat,initial: List<&2,List<&2,Nat>>}

def initial(a: Site) -> List<&2,List<&2,Nat>>:
  match a:
    case At{_,_,_,_,_,zs}: zs

def owner(a: Site,xs: List<&2,List<&2,Nat>>) -> W.Slot:
  match a:
    case At{r,d,h,e,g,zs}: W.get(T.headers(xs,zs,0n,False{},r,d,h,e,g),0n)

def step(u: W.Code) -> W.Code:
  W.rewind(C.ops(),u)

def onward(u: W.Code) -> W.Code:
  A.after(5n,step(u))

def test() -> W.Code:
  A.block(4n,C.ops())

def arms(c: W.Code) -> W.Code:
  match c:
    case W.If32{a,_,_}: a
    case _: W.End{}

def encoded() -> W.Code:
  arms(A.after(43n,test()))

def setter(c: W.Code) -> W.Code:
  match c:
    case W.Call{_,4n,b,_}: b
    case _: W.End{}

def policy(f: Bool) -> W.Locals:
  W.FlagAt{96n,52n,1n,f,W.BaseLocals{}}

# The setter with the row count of the header.
def write(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,f: Bool,+v: Bool) -> S.Value:
  +old = D.cell(ys,i,23n)
  +tag = S.sum(64n,i,1n)
  S.choose(S.bit(Bool.not(f)),
    F.write(Nat.cmp(i,n),Nat.is_eq(S.signed_shift(old,16n),tag),xs,ys,i,old,tag,v),S.Good{D.keep(xs,ys,v)})

def left(+u: W.Code,+xs: List<&2,List<&2,Nat>>,f: W.Flow,+m: Nat,+mode: C.Mode) -> S.Value:
  C.finish(xs,C.exec(onward(u),W.leave(f),m,mode),m,mode)

# Resume after a local.get whose value is known only by an equation.
def pushed(k: Nat,x: W.Slot,ls: W.Locals,s: W.Stack,ys: List<&2,List<&2,Nat>>,m: Nat,mode: C.Mode) -> W.Flow:
  C.exec(A.after(k,test()),W.push(x,ls,s,C.state(ys)),m,mode)

def hit(+u: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: W.Slot,+b: W.Slot,+g: W.Locals,
        +ls: W.Locals,+m: Nat,+mode: C.Mode) -> S.Value:
  +args : W.Stack = W.Push{W.Flag{True{}},W.Push{W.Long{0n},W.Push{b,W.Push{a,W.EmptyStack{}}}}}
  +set = C.exec(setter(A.after(50n,test())),W.enter(4n,args,g,C.state(ys)),m,mode)
  left(u,xs,C.exec(A.after(51n,test()),W.resume(set,ls),m,mode),m,mode)

def stored(+u: W.Code,+a: Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
           +ls: W.Locals,+m: Nat,+mode: C.Mode) ->
  {hit(u,xs,ys,owner(a,xs),W.Long{i},policy(f),ls,m,mode) == write(S.rows(initial(a)),xs,ys,i,f,True{}) : S.Value}:
  match a f mode:
    case At{r,d,h,e,g,zs} True{} C.Top{_}: {==}
    case At{r,d,h,e,g,zs} True{} C.Round{}: {==}
    case At{r,d,h,e,g,zs} False{} C.Top{_}: {==}
    case At{r,d,h,e,g,zs} False{} C.Round{}: {==}

def found(+u: W.Code,+a: Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
          +ls: W.Locals,+m: Nat,+mode: C.Mode,
          rec: {W.get(ls,0n) == owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          flag: {W.shared(ls) == policy(f) : W.Locals}) ->
  {left(u,xs,C.exec(A.after(46n,test()),C.start(ls,ys),m,mode),m,mode) == write(S.rows(initial(a)),xs,ys,i,f,True{}) : S.Value}:
  match a mode:
    case At{+r,+d,+h,+e,+g,+zs} C.Top{+k}:
      +mode : C.Mode = C.Top{k}
      +a : Site = At{r,d,h,e,g,zs}
      +goal = write(S.rows(initial(a)),xs,ys,i,f,True{})
      +p = owner(a,xs)
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {left(u,xs,pushed(47n,_,ls,W.EmptyStack{},ys,m,mode),m,mode) == goal : S.Value}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {left(u,xs,pushed(48n,_,ls,W.Push{p,W.EmptyStack{}},ys,m,mode),m,mode) == goal : S.Value}
      %Equal.sym(W.Locals,W.shared(ls),policy(f),flag) : {hit(u,xs,ys,p,W.Long{i},_,ls,m,mode) == goal : S.Value}
      stored(u,a,xs,ys,i,f,ls,m,mode)
    case At{+r,+d,+h,+e,+g,+zs} C.Round{}:
      +mode : C.Mode = C.Round{}
      +a : Site = At{r,d,h,e,g,zs}
      +goal = write(S.rows(initial(a)),xs,ys,i,f,True{})
      +p = owner(a,xs)
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {left(u,xs,pushed(47n,_,ls,W.EmptyStack{},ys,m,mode),m,mode) == goal : S.Value}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {left(u,xs,pushed(48n,_,ls,W.Push{p,W.EmptyStack{}},ys,m,mode),m,mode) == goal : S.Value}
      %Equal.sym(W.Locals,W.shared(ls),policy(f),flag) : {hit(u,xs,ys,p,W.Long{i},_,ls,m,mode) == goal : S.Value}
      stored(u,a,xs,ys,i,f,ls,m,mode)

# The exit after the loop runs the same setter with a false answer.
def last_set(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+a: W.Slot,+b: W.Slot,+g: W.Locals,
             +ls: W.Locals,+m: Nat,+mode: C.Mode) -> S.Value:
  +args : W.Stack = W.Push{W.Flag{False{}},W.Push{W.Long{0n},W.Push{b,W.Push{a,W.EmptyStack{}}}}}
  +set = C.exec(setter(A.after(4n,C.rest())),W.enter(4n,args,g,C.state(ys)),m,mode)
  sent = C.exec(A.after(5n,C.rest()),W.resume(set,ls),m,mode)
  C.observe(xs,C.exec(C.last(),W.leave(sent),m,mode))

def cleared(+a: Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
            +ls: W.Locals,+m: Nat,+mode: C.Mode) ->
  {last_set(xs,ys,owner(a,xs),W.Long{i},policy(f),ls,m,mode) == write(S.rows(initial(a)),xs,ys,i,f,False{}) : S.Value}:
  match a f mode:
    case At{r,d,h,e,g,zs} True{} C.Top{_}: {==}
    case At{r,d,h,e,g,zs} True{} C.Round{}: {==}
    case At{r,d,h,e,g,zs} False{} C.Top{_}: {==}
    case At{r,d,h,e,g,zs} False{} C.Round{}: {==}

def closing(k: Nat,+xs: List<&2,List<&2,Nat>>,x: W.Slot,ls: W.Locals,s: W.Stack,ys: List<&2,List<&2,Nat>>,+m: Nat,+mode: C.Mode) -> S.Value:
  sent = C.exec(A.after(k,C.rest()),W.push(x,ls,s,C.state(ys)),m,mode)
  C.observe(xs,C.exec(C.last(),W.leave(sent),m,mode))

def missed(+a: Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,
          +ls: W.Locals,+m: Nat,+mode: C.Mode,
          rec: {W.get(ls,0n) == owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
          flag: {W.shared(ls) == policy(f) : W.Locals}) ->
  {C.finish(xs,W.Jump{1n,ls,C.state(ys)},m,mode) == write(S.rows(initial(a)),xs,ys,i,f,False{}) : S.Value}:
  match a mode:
    case At{+r,+d,+h,+e,+g,+zs} C.Top{+k}:
      +mode : C.Mode = C.Top{k}
      +a : Site = At{r,d,h,e,g,zs}
      +goal = write(S.rows(initial(a)),xs,ys,i,f,False{})
      +p = owner(a,xs)
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {closing(1n,xs,_,ls,W.EmptyStack{},ys,m,mode) == goal : S.Value}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {closing(2n,xs,_,ls,W.Push{p,W.EmptyStack{}},ys,m,mode) == goal : S.Value}
      %Equal.sym(W.Locals,W.shared(ls),policy(f),flag) : {last_set(xs,ys,p,W.Long{i},_,ls,m,mode) == goal : S.Value}
      cleared(a,xs,ys,i,f,ls,m,mode)
    case At{+r,+d,+h,+e,+g,+zs} C.Round{}:
      +mode : C.Mode = C.Round{}
      +a : Site = At{r,d,h,e,g,zs}
      +goal = write(S.rows(initial(a)),xs,ys,i,f,False{})
      +p = owner(a,xs)
      %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
        {closing(1n,xs,_,ls,W.EmptyStack{},ys,m,mode) == goal : S.Value}
      %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
        {closing(2n,xs,_,ls,W.Push{p,W.EmptyStack{}},ys,m,mode) == goal : S.Value}
      %Equal.sym(W.Locals,W.shared(ls),policy(f),flag) : {last_set(xs,ys,p,W.Long{i},_,ls,m,mode) == goal : S.Value}
      cleared(a,xs,ys,i,f,ls,m,mode)

# The node table as the receiver exposes it, and the registers that a
# table lookup leaves behind.
def links(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,h,_}}: h
    case _: W.Unknown{}

def table(h: W.Slot) -> W.Slot:
  match h:
    case W.Header{_,r}: r
    case _: W.Unknown{}

def fetch(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = links(p)
  W.SetAt{7n,table(h),W.SetAt{3n,h,ls}}

def chosen(+p: W.Slot,j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Long{j},fetch(p,fetch(p,ls))}

def cursor(j: Nat,base: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Long{j},base}

def next(xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  S.link(True{},D.cell(xs,j,6n))

def after(full: Bool,+p: W.Slot,+j: Nat,+base: W.Locals) -> W.Locals:
  Bool.pick(W.Locals,full,chosen(p,j,cursor(j,base)),fetch(p,cursor(j,base)))

def go(+u: W.Code,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,ls: W.Locals,+m: Nat,+mode: C.Mode) -> S.Value:
  C.finish(xs,C.exec(onward(u),C.start(ls,ys),m,mode),m,mode)

def loop(+u: W.Code,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,ls: W.Locals,+m: Nat,+mode: C.Mode) -> S.Value:
  C.finish(xs,C.exec(u,C.start(ls,ys),m,mode),m,mode)

def advance(+u: W.Code,+a: Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+full: Bool,
            +base: W.Locals,+m: Nat,+mode: C.Mode,rec: {W.get(base,0n) == owner(a,xs) : W.Slot}) ->
  {go(u,xs,ys,after(full,owner(a,xs),j,base),m,mode) ==
   Q.load(1n,Nat.cmp(j,S.rows(xs)),
     loop(u,xs,ys,cursor(next(xs,j),fetch(owner(a,xs),after(full,owner(a,xs),j,base))),m,mode)) : S.Value}:
  match a full mode:
    case At{+r,+d,+h,+e,+g,+zs} True{} C.Top{+k}:
      +mode : C.Mode = C.Top{k}
      +a : Site = At{r,d,h,e,g,zs}
      +ls = after(True{},owner(a,xs),j,base)
      +goal = Q.load(1n,Nat.cmp(j,S.rows(xs)),loop(u,xs,ys,cursor(next(xs,j),fetch(owner(a,xs),ls)),m,mode))
      %Equal.sym(W.Slot,W.get(base,0n),owner(a,xs),rec) :
        {C.finish(xs,C.exec(A.after(1n,onward(u)),W.push(_,ls,W.EmptyStack{},C.state(ys)),m,mode),m,mode) == goal : S.Value}
      {==}
    case At{+r,+d,+h,+e,+g,+zs} True{} C.Round{}:
      +mode : C.Mode = C.Round{}
      +a : Site = At{r,d,h,e,g,zs}
      +ls = after(True{},owner(a,xs),j,base)
      +goal = Q.load(1n,Nat.cmp(j,S.rows(xs)),loop(u,xs,ys,cursor(next(xs,j),fetch(owner(a,xs),ls)),m,mode))
      %Equal.sym(W.Slot,W.get(base,0n),owner(a,xs),rec) :
        {C.finish(xs,C.exec(A.after(1n,onward(u)),W.push(_,ls,W.EmptyStack{},C.state(ys)),m,mode),m,mode) == goal : S.Value}
      {==}
    case At{+r,+d,+h,+e,+g,+zs} False{} C.Top{+k}:
      +mode : C.Mode = C.Top{k}
      +a : Site = At{r,d,h,e,g,zs}
      +ls = after(False{},owner(a,xs),j,base)
      +goal = Q.load(1n,Nat.cmp(j,S.rows(xs)),loop(u,xs,ys,cursor(next(xs,j),fetch(owner(a,xs),ls)),m,mode))
      %Equal.sym(W.Slot,W.get(base,0n),owner(a,xs),rec) :
        {C.finish(xs,C.exec(A.after(1n,onward(u)),W.push(_,ls,W.EmptyStack{},C.state(ys)),m,mode),m,mode) == goal : S.Value}
      {==}
    case At{+r,+d,+h,+e,+g,+zs} False{} C.Round{}:
      +mode : C.Mode = C.Round{}
      +a : Site = At{r,d,h,e,g,zs}
      +ls = after(False{},owner(a,xs),j,base)
      +goal = Q.load(1n,Nat.cmp(j,S.rows(xs)),loop(u,xs,ys,cursor(next(xs,j),fetch(owner(a,xs),ls)),m,mode))
      %Equal.sym(W.Slot,W.get(base,0n),owner(a,xs),rec) :
        {C.finish(xs,C.exec(A.after(1n,onward(u)),W.push(_,ls,W.EmptyStack{},C.state(ys)),m,mode),m,mode) == goal : S.Value}
      {==}

# The type test is itself inlined twice, with two bounds checks. Both
# read the header, so its row count is explicit here.
def scalar(+n: Nat,+ys: List<&2,List<&2,Nat>>,+k: Nat,yes: S.Value,no: S.Value) -> S.Value:
  +row = S.row_at(ys,k)
  H.check(Cmp.is_lt(Z.compare(k,0n)),Cmp.is_ge(Z.compare(k,n)),Nat.cmp(k,n),
    S.cell(row,10n),S.cell(row,0n),S.cell(row,11n),yes,no)

def tested(k: Nat,x: W.Slot,ls: W.Locals,s: W.Stack,ys: List<&2,List<&2,Nat>>,+m: Nat,+mode: C.Mode) -> W.Flow:
  flag = C.exec(A.after(k,encoded()),W.push(x,ls,s,C.state(ys)),m,mode)
  C.exec(A.after(44n,test()),W.leave(flag),m,mode)

def field(+u: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,ls: W.Locals,+m: Nat,+mode: C.Mode) -> S.Value:
  left(u,xs,C.exec(A.after(46n,test()),C.start(ls,ys),m,mode),m,mode)

def typed(+u: W.Code,+a: Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
          +base: W.Locals,+m: Nat,+mode: C.Mode,+rec: {W.get(base,0n) == owner(a,xs) : W.Slot}) ->
  {left(u,xs,tested(1n,W.get(base,0n),after(False{},owner(a,xs),j,base),W.EmptyStack{},ys,m,mode),m,mode) ==
   Q.load(0n,Nat.cmp(j,S.rows(xs)),scalar(S.rows(initial(a)),ys,S.link(True{},D.cell(xs,j,10n)),
     field(u,xs,ys,after(True{},owner(a,xs),j,base),m,mode),go(u,xs,ys,after(True{},owner(a,xs),j,base),m,mode))) : S.Value}:
  match a mode:
    case At{+r,+d,+h,+e,+g,+zs} C.Top{+k}:
      +mode : C.Mode = C.Top{k}
      +a : Site = At{r,d,h,e,g,zs}
      +p = owner(a,xs)
      +ls = after(False{},p,j,base)
      +goal = Q.load(0n,Nat.cmp(j,S.rows(xs)),scalar(S.rows(initial(a)),ys,S.link(True{},D.cell(xs,j,10n)),
        field(u,xs,ys,after(True{},p,j,base),m,mode),go(u,xs,ys,after(True{},p,j,base),m,mode)))
      %Equal.sym(W.Slot,W.get(base,0n),p,rec) :
        {left(u,xs,tested(1n,_,ls,W.EmptyStack{},ys,m,mode),m,mode) == goal : S.Value}
      %Equal.sym(W.Slot,W.get(base,0n),p,rec) :
        {left(u,xs,tested(2n,_,ls,W.Push{p,W.EmptyStack{}},ys,m,mode),m,mode) == goal : S.Value}
      {==}
    case At{+r,+d,+h,+e,+g,+zs} C.Round{}:
      +mode : C.Mode = C.Round{}
      +a : Site = At{r,d,h,e,g,zs}
      +p = owner(a,xs)
      +ls = after(False{},p,j,base)
      +goal = Q.load(0n,Nat.cmp(j,S.rows(xs)),scalar(S.rows(initial(a)),ys,S.link(True{},D.cell(xs,j,10n)),
        field(u,xs,ys,after(True{},p,j,base),m,mode),go(u,xs,ys,after(True{},p,j,base),m,mode)))
      %Equal.sym(W.Slot,W.get(base,0n),p,rec) :
        {left(u,xs,tested(1n,_,ls,W.EmptyStack{},ys,m,mode),m,mode) == goal : S.Value}
      %Equal.sym(W.Slot,W.get(base,0n),p,rec) :
        {left(u,xs,tested(2n,_,ls,W.Push{p,W.EmptyStack{}},ys,m,mode),m,mode) == goal : S.Value}
      {==}

def dead(xs: List<&2,List<&2,Nat>>,j: Nat) -> Bool:
  Nat.is_eq(B.single(19n,D.cell(xs,j,1n)),0n)

def entry(+u: W.Code,+a: Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
          +base: W.Locals,+m: Nat,+mode: C.Mode,rec: {W.get(base,0n) == owner(a,xs) : W.Slot}) ->
  {left(u,xs,C.exec(test(),C.start(cursor(j,base),ys),m,mode),m,mode) ==
   Q.load(1n,Nat.cmp(j,S.rows(xs)),S.choose(S.bit(dead(xs,j)),
     left(u,xs,tested(1n,W.get(base,0n),after(False{},owner(a,xs),j,base),W.EmptyStack{},ys,m,mode),m,mode),
     go(u,xs,ys,after(False{},owner(a,xs),j,base),m,mode))) : S.Value}:
  match a mode:
    case At{+r,+d,+h,+e,+g,+zs} C.Top{+k}:
      +mode : C.Mode = C.Top{k}
      +a : Site = At{r,d,h,e,g,zs}
      +p = owner(a,xs)
      +ls = cursor(j,base)
      +tail = after(False{},p,j,base)
      +goal = Q.load(1n,Nat.cmp(j,S.rows(xs)),S.choose(S.bit(dead(xs,j)),
        left(u,xs,tested(1n,W.get(base,0n),tail,W.EmptyStack{},ys,m,mode),m,mode),go(u,xs,ys,tail,m,mode)))
      %Equal.sym(W.Slot,W.get(base,0n),p,rec) :
        {left(u,xs,C.exec(A.after(1n,test()),W.push(_,ls,W.EmptyStack{},C.state(ys)),m,mode),m,mode) == goal : S.Value}
      {==}
    case At{+r,+d,+h,+e,+g,+zs} C.Round{}:
      +mode : C.Mode = C.Round{}
      +a : Site = At{r,d,h,e,g,zs}
      +p = owner(a,xs)
      +ls = cursor(j,base)
      +tail = after(False{},p,j,base)
      +goal = Q.load(1n,Nat.cmp(j,S.rows(xs)),S.choose(S.bit(dead(xs,j)),
        left(u,xs,tested(1n,W.get(base,0n),tail,W.EmptyStack{},ys,m,mode),m,mode),go(u,xs,ys,tail,m,mode)))
      %Equal.sym(W.Slot,W.get(base,0n),p,rec) :
        {left(u,xs,C.exec(A.after(1n,test()),W.push(_,ls,W.EmptyStack{},C.state(ys)),m,mode),m,mode) == goal : S.Value}
      {==}

# A whole visit, with the outcomes of its four exits still in terms of
# the machine.
def visit(+n: Nat,+u: W.Code,+a: Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
          +base: W.Locals,+m: Nat,+mode: C.Mode) -> S.Value:
  +p = owner(a,xs)
  +o = Nat.cmp(j,S.rows(xs))
  tail = scalar(n,ys,S.link(True{},D.cell(xs,j,10n)),
     field(u,xs,ys,after(True{},p,j,base),m,mode),go(u,xs,ys,after(True{},p,j,base),m,mode))
  S.choose(S.bit(Cmp.is_lt(Z.compare(j,0n))),C.finish(xs,W.Jump{1n,cursor(j,base),C.state(ys)},m,mode),
    Q.load(1n,o,S.choose(S.bit(dead(xs,j)),Q.load(0n,o,tail),go(u,xs,ys,after(False{},p,j,base),m,mode))))

def opening(+u: W.Code,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+base: W.Locals,+m: Nat,+mode: C.Mode) ->
  {loop(step(u),xs,ys,cursor(j,base),m,mode) ==
   S.choose(S.bit(Cmp.is_lt(Z.compare(j,0n))),C.finish(xs,W.Jump{1n,cursor(j,base),C.state(ys)},m,mode),
     left(u,xs,C.exec(test(),C.start(cursor(j,base),ys),m,mode),m,mode)) : S.Value}:
  match mode:
    case C.Top{_}: {==}
    case C.Round{}: {==}

def turn(+u: W.Code,+a: Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
         +base: W.Locals,+m: Nat,+mode: C.Mode,+rec: {W.get(base,0n) == owner(a,xs) : W.Slot}) ->
  {loop(step(u),xs,ys,cursor(j,base),m,mode) == visit(S.rows(initial(a)),u,a,xs,ys,j,base,m,mode) : S.Value}:
  +p = owner(a,xs)
  +o = Nat.cmp(j,S.rows(xs))
  +tail = after(False{},p,j,base)
  +full = after(True{},p,j,base)
  +start = loop(step(u),xs,ys,cursor(j,base),m,mode)
  +end = C.finish(xs,W.Jump{1n,cursor(j,base),C.state(ys)},m,mode)
  +neg = S.bit(Cmp.is_lt(Z.compare(j,0n)))
  +mid = left(u,xs,C.exec(test(),C.start(cursor(j,base),ys),m,mode),m,mode)
  +cell = left(u,xs,tested(1n,W.get(base,0n),tail,W.EmptyStack{},ys,m,mode),m,mode)
  +kind = scalar(S.rows(initial(a)),ys,S.link(True{},D.cell(xs,j,10n)),field(u,xs,ys,full,m,mode),go(u,xs,ys,full,m,mode))
  %typed(u,a,xs,ys,j,base,m,mode,rec) :
    {start == S.choose(neg,end,Q.load(1n,o,S.choose(S.bit(dead(xs,j)),_,go(u,xs,ys,tail,m,mode)))) : S.Value}
  %entry(u,a,xs,ys,j,base,m,mode,rec) : {start == S.choose(neg,end,_) : S.Value}
  opening(u,xs,ys,j,base,m,mode)
