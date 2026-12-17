import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./Signed.bend as Z

def program(child: W.Code,tail: W.Code) -> W.Code:
  C.step(child,tail)

def start(c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,s: W.Stack,m: Nat) -> W.Flow:
  W.exec(c,W.push(v,ls,s,R.state(ys)),m)

def run(+c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  start(A.after(1n,c),ls,ys,v,W.EmptyStack{},m)

def dropped(child: W.Code,tail: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,m: Nat) ->
  {F.path(run(program(child,tail),ls,ys,W.Limit{True{},0n},m)) == W.Jump{1n,ls,R.state(ys)} : W.Flow}:
  {==}

def body(+code: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,p: W.Slot,m: Nat) -> W.Flow:
  start(A.after(5n,code),ls,ys,p,W.EmptyStack{},m)

def guard(+child: W.Code,+tail: W.Code,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat) ->
  {F.path(run(program(child,tail),ls,ys,W.Long{j},m)) ==
   Bool.pick(W.Flow,Cmp.is_lt(Z.compare(j,0n)),W.Jump{1n,ls,R.state(ys)},
             F.path(body(program(child,tail),ls,ys,W.get(ls,0n),m))) : W.Flow}:
  {==}


def header(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,h,_}}: h
    case _: W.Unknown{}

def table(h: W.Slot) -> W.Slot:
  match h:
    case W.Header{_,rows}: rows
    case _: W.Unknown{}

def base(t: W.Slot) -> W.Stack:
  match t:
    case W.Rows{ptr,n,c,xs}: W.Push{W.RowBase{ptr,n,c,xs},W.EmptyStack{}}
    case _: W.EmptyStack{}

def field(t: W.Slot,j: Nat) -> W.Slot:
  match t:
    case W.Rows{ptr,n,W.ReadOnly{c},xs}: W.row_pointer(ptr,n,c,xs,j)
    case _: W.Unknown{}

def frame(p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = header(p)
  W.SetAt{5n,table(h),W.SetAt{8n,h,ls}}

def ready(+p: W.Slot,ls: W.Locals,j: Nat) -> W.Locals:
  W.SetAt{8n,field(table(header(p)),j),frame(p,ls)}

def check(c: W.Code,p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  start(A.after(22n,c),frame(p,ls),ys,v,W.EmptyStack{},m)

def load(c: W.Code,+p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,m: Nat) -> W.Flow:
  start(A.after(30n,c),frame(p,ls),ys,v,base(table(header(p))),m)

def enter(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
          +m: Nat,+child: W.Code,+tail: W.Code) ->
  {F.path(body(program(child,tail),ls,ys,R.owner(a,xs),m)) ==
   F.path(check(program(child,tail),R.owner(a,xs),ls,ys,W.get(ls,4n),m)) : W.Flow}:
  {==}

def mid(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
        +m: Nat,+child: W.Code,+tail: W.Code,+j: Nat) ->
  {F.path(check(program(child,tail),R.owner(a,xs),ls,ys,W.Long{j},m)) ==
   Bool.pick(W.Flow,Nat.is_ge(j,S.rows(xs)),W.Trap{},F.path(load(program(child,tail),R.owner(a,xs),ls,ys,W.get(ls,4n),m))) : W.Flow}:
  {==}

def call(child: W.Code) -> W.Code:
  A.block(35n,C.body(child))

def advance(tail: W.Code) -> W.Code:
  A.after(36n,program(W.End{},tail))

def tested(child: W.Code,tail: W.Code,p: W.Slot,j: Nat,ls: W.Locals,ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  begin = R.start(ready(p,ls,j),ys)
  W.exec(advance(tail),W.leave(W.exec(call(child),begin,m)),m)

def post(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
         +m: Nat,+child: W.Code,+tail: W.Code,+j: Nat) ->
  {F.path(load(program(child,tail),R.owner(a,xs),ls,ys,W.Long{j},m)) ==
   Bool.pick(W.Flow,Nat.is_lt(j,S.rows(xs)),F.path(tested(child,tail,R.owner(a,xs),j,ls,ys,m)),W.Trap{}) : W.Flow}:
  {==}

def valid(+sign: Cmp,+bound: Cmp,stop: W.Flow,next: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(sign),stop,
    Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(bound),next,W.Trap{})))

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+ls: W.Locals,
             +m: Nat,+child: W.Code,+tail: W.Code,+j: Nat,
             rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+cur: {W.get(ls,4n) == W.Long{j} : W.Slot}) ->
  {F.path(W.exec(program(child,tail),R.start(ls,ys),m)) ==
   valid(Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),W.Jump{1n,ls,R.state(ys)},
         F.path(tested(child,tail,R.owner(a,xs),j,ls,ys,m))) : W.Flow}:
  +p = R.owner(a,xs)
  +op = program(child,tail)
  +neg = Cmp.is_lt(Z.compare(j,0n))
  +sign = Z.compare(j,0n)
  +back : W.Flow = W.Jump{1n,ls,R.state(ys)}
  +next = F.path(tested(child,tail,p,j,ls,ys,m))
  +bound = Nat.cmp(j,S.rows(xs))
  +pass = F.path(load(op,p,ls,ys,W.get(ls,4n),m))
  +rhs = valid(sign,bound,back,next)
  %Equal.sym(W.Slot,W.get(ls,4n),W.Long{j},cur) :
    {F.path(run(op,ls,ys,_,m)) == rhs : W.Flow}
  %Equal.sym(W.Flow,F.path(run(op,ls,ys,W.Long{j},m)),Bool.pick(W.Flow,neg,back,F.path(body(op,ls,ys,W.get(ls,0n),m))),
    guard(child,tail,ls,ys,j,m)) : {_ == rhs : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,rec) :
    {Bool.pick(W.Flow,neg,back,F.path(body(op,ls,ys,_,m))) == rhs : W.Flow}
  %Equal.sym(W.Flow,F.path(body(op,ls,ys,p,m)),F.path(check(op,p,ls,ys,W.get(ls,4n),m)),enter(a,xs,ys,ls,m,child,tail)) :
    {Bool.pick(W.Flow,neg,back,_) == rhs : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,4n),W.Long{j},cur) :
    {Bool.pick(W.Flow,neg,back,F.path(check(op,p,ls,ys,_,m))) == rhs : W.Flow}
  %Equal.sym(W.Flow,F.path(check(op,p,ls,ys,W.Long{j},m)),Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},pass),
    mid(a,xs,ys,ls,m,child,tail,j)) : {Bool.pick(W.Flow,neg,back,_) == rhs : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,4n),W.Long{j},cur) :
    {Bool.pick(W.Flow,neg,back,Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},F.path(load(op,p,ls,ys,_,m)))) == rhs : W.Flow}
  %Equal.sym(W.Flow,F.path(load(op,p,ls,ys,W.Long{j},m)),Bool.pick(W.Flow,Cmp.is_lt(bound),next,W.Trap{}),
    post(a,xs,ys,ls,m,child,tail,j)) :
    {Bool.pick(W.Flow,neg,back,Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},_)) == rhs : W.Flow}
  {==}
